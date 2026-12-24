import Lumii.Driver.Primitive

/-!
One tick visits one node of the fixed ROM. The data array has `4*b`
cells; only the simulation proof uses the unbounded `File`.
-/

open Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver.Addressed.Primitive
noncomputable section

structure Store (b : ℕ) where
  reg : Reg
  top : Lane → ℕ
  tmp : Fin 4 → ℝ
  addr : ℕ
  mem : Fin (4*b) → ℝ

def cut (b : ℕ) (x : File) : Store b :=
  ⟨x.reg,x.top,x.tmp,x.addr,fun i => x.mem i.val⟩

variable {b : ℕ}

def Atom.Valid (op : Atom) (x : Store b) : Prop :=
  match op with
  | .read _ | .write _ => x.addr < 4*b
  | .dec a => 0 < x.top a
  | .div => x.tmp 0 ≠ 0
  | .root => 0 ≤ x.tmp 0
  | _ => True

instance (op : Atom) (x : Store b) : Decidable (op.Valid x) := by
  cases op <;> simp only [Atom.Valid] <;> infer_instance

/-- The access guard itself supplies the finite index for a read or write. -/
def Atom.perform (op : Atom) (x : Store b) (h : op.Valid x) : Store b :=
  match op with
  | .zero => {x with tmp := Function.update x.tmp 0 0}
  | .one => {x with tmp := Function.update x.tmp 0 1}
  | .load i => {x with tmp := Function.update x.tmp 0 (x.reg i)}
  | .save i => {x with reg := Function.update x.reg i (x.tmp 0)}
  | .add => {x with tmp := Function.update x.tmp 0 (x.tmp 1 + x.tmp 0)}
  | .sub => {x with tmp := Function.update x.tmp 0 (x.tmp 1 - x.tmp 0)}
  | .mul => {x with tmp := Function.update x.tmp 0 (x.tmp 1 * x.tmp 0)}
  | .div => {x with tmp := Function.update x.tmp 0 (x.tmp 1 / x.tmp 0)}
  | .root => {x with tmp := Function.update x.tmp 0 (Real.sqrt (x.tmp 0))}
  | .dec a => {x with top := Function.update x.top a (x.top a - 1)}
  | .inc a => {x with top := Function.update x.top a (x.top a + 1)}
  | .base a => {x with addr := 4 * x.top a}
  | .offset a => {x with addr := x.addr + number a}
  | .read i => {x with tmp := Function.update x.tmp i (x.mem ⟨x.addr,h⟩)}
  | .write i => {x with mem := Function.update x.mem ⟨x.addr,h⟩ (x.tmp i)}

def Test.check (c : Test) (x : Store b) : Bool :=
  match c with
  | .short a k => decide (x.top a < k.val)
  | .le i j => decide (x.tmp i ≤ x.tmp j)
  | .zero => decide (x.tmp 0 = 0)
  | .negative => decide (x.tmp 0 < 0)

structure Config (b : ℕ) where
  /-- A pointer to a node in the fixed ROM, or `none` at exit. -/
  pc : Option Block
  file : Store b

def entry (p : Program) (i : ℕ) (x : Store b) : Config b := ⟨p[i]?,x⟩

/-- Invalid operations stall. Only a jump fetches another ROM entry. -/
def tick (p : Program) (x : Config b) : Config b :=
  match x.pc with
  | none => x
  | some (.jump i) => entry p i x.file
  | some (.exec op tail) =>
    if h : op.Valid x.file then ⟨some tail,op.perform x.file h⟩ else x
  | some (.branch c yes no) => ⟨some (if c.check x.file then yes else no),x.file⟩

def Safe (x : Config b) : Prop :=
  (∀ a, x.file.top a ≤ b) ∧
    match x.pc with
    | some (.exec op _) => op.Valid x.file
    | _ => True

def Span (p : Program) (x y : Config b) (i : ℕ) : Prop :=
  (tick p)^[i] x = y ∧ ∀ l < i, Safe ((tick p)^[l] x)

variable {p : Program} {x y z : Config b} {i j : ℕ}

theorem Span.refl (p : Program) (x : Config b) : Span p x x 0 :=
  ⟨rfl,by simp⟩

theorem Span.single (h : Safe x) (he : tick p x = y) : Span p x y 1 :=
  ⟨he,by intro l hl; rw [show l = 0 by omega]; exact h⟩

theorem Span.join (h : Span p x y i) (g : Span p y z j) : Span p x z (i+j) := by
  constructor
  · rw [Nat.add_comm,Function.iterate_add_apply,h.1,g.1]
  · intro l hl
    by_cases hli : l < i
    · exact h.2 l hli
    · rw [show l = l-i+i by omega,Function.iterate_add_apply,h.1]
      exact g.2 _ (by omega)

theorem Atom.valid_cut {op : Atom} {x : File} (h : op.Safe b x) : op.Valid (cut b x) := by
  cases op <;> exact h

theorem Atom.perform_cut {op : Atom} {x : File} (h : op.Safe b x) :
    op.perform (cut b x) (valid_cut h) = cut b (op.act x) := by
  cases op <;> try rfl
  case write i =>
    exact congrArg (fun m => {cut b x with mem := m})
      (Function.update_comp_eq_of_injective x.mem Fin.val_injective
        (⟨x.addr,h⟩ : Fin (4*b)) (x.tmp i)).symm

theorem Test.check_cut (c : Test) (x : File) : c.check (cut b x) = c.run x := by
  cases c <;> rfl

/-- Follow the chosen path, counting the final jump but not executing
the node at its destination. -/
theorem block_span (p : Program) (c : Block) {b : ℕ} (x : File) (h : c.Safe b x) :
    ∃ k ≤ c.height, Span p ⟨some c,cut b x⟩ (entry p (c.eval x).1 (cut b (c.eval x).2)) k := by
  induction c generalizing x with
  | jump i => exact ⟨1,le_rfl,Span.single ⟨h,trivial⟩ rfl⟩
  | exec op tail ih =>
    obtain ⟨k,hk,rest⟩ := ih (op.act x) h.2.2
    have hv := Atom.valid_cut h.2.1
    have hs : Safe ⟨some (.exec op tail),cut b x⟩ := ⟨h.1,hv⟩
    refine ⟨1+k,Nat.add_le_add_left hk 1,(Span.single hs ?_).join rest⟩
    simp only [tick,dite_eq_left hv,Atom.perform_cut h.2.1]
  | branch c yes no hy hn =>
    have hs : Safe ⟨some (.branch c yes no),cut b x⟩ := ⟨h.fits,trivial⟩
    cases hc : c.run x <;> simp [Block.Safe,Block.eval,hc] at h ⊢
    · obtain ⟨k,hk,rest⟩ := hn x h
      refine ⟨1+k,Nat.add_le_add_left (hk.trans (le_max_right ..)) 1,
        (Span.single hs ?_).join rest⟩
      simp [tick,Test.check_cut,hc]
    · obtain ⟨k,hk,rest⟩ := hy x h
      refine ⟨1+k,Nat.add_le_add_left (hk.trans (le_max_left ..)) 1,
        (Span.single hs ?_).join rest⟩
      simp [tick,Test.check_cut,hc]

end
end Lumii.Driver.Addressed.Primitive
