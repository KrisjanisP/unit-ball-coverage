import Lumii.Driver.PrimitiveControl
import Lumii.Driver.PrimitiveRun

/-!
The ROM contains only instructions with finite targets. Block lookup is
part of its construction, not a transition of the machine. An invalid
operation has no step; validity is a proof obligation, not a branch.
-/

namespace Lumii.Driver.Addressed.Primitive.Flat

inductive Instr (k : ℕ) where
  | stop
  | jump (next : Fin k)
  | exec (op : Atom) (next : Fin k)
  | branch (c : Test) (yes no : Fin k)

structure ROM where
  size : ℕ
  code : Vector (Instr size) size
  start : Fin size
  stop : Fin size

structure State (k b : ℕ) where
  pc : Fin k
  file : Store b

variable {b : ℕ}

def Step (r : ROM) (x y : State r.size b) : Prop :=
  match r.code[x.pc] with
  | .stop => y = x
  | .jump next => y = ⟨next,x.file⟩
  | .exec op next => ∃ h : op.Valid x.file, y = ⟨next,op.perform x.file h⟩
  | .branch c yes no => y = ⟨if c.check x.file then yes else no,x.file⟩

def Safe (r : ROM) (x : State r.size b) : Prop :=
  (∀ a, x.file.top a ≤ b) ∧
    match r.code[x.pc] with
    | .exec op _ => op.Valid x.file
    | _ => True

variable {r : ROM} {x y z : State r.size b}

theorem Step.deterministic (hy : Step r x y) (hz : Step r x z) : y = z := by
  unfold Step at hy hz
  cases hi : r.code[x.pc] <;> rw [hi] at hy hz
  · exact Eq.trans hy (Eq.symm hz)
  · exact Eq.trans hy (Eq.symm hz)
  · obtain ⟨_,rfl⟩ := hy
    obtain ⟨_,rfl⟩ := hz
    rfl
  · exact Eq.trans hy (Eq.symm hz)

theorem Step.valid (h : Step r x y) {op : Atom} {next : Fin r.size}
    (hi : r.code[x.pc] = .exec op next) : op.Valid x.file := by
  rw [Step,hi] at h
  obtain ⟨hv,_⟩ := h
  exact hv

deriving instance DecidableEq for Atom, Test, Block

/-- Equal blocks share the first occurrence. The fallback is unused for
controls of a run from any entry, including out-of-range entries. -/
def locate (p : Program) (pc : Option Block) : Fin (controls p).length :=
  if h : pc ∈ controls p then
    ⟨(controls p).idxOf pc,List.idxOf_lt_length_of_mem h⟩
  else ⟨0,Nat.zero_lt_succ _⟩

theorem getElem_locate {p : Program} {pc : Option Block} (h : pc ∈ controls p) :
    (controls p)[locate p pc] = pc := by
  simp only [locate,dite_eq_left h,Fin.getElem_fin,List.getElem_idxOf]

def encode (p : Program) : Option Block → Instr (controls p).length
  | none => .stop
  | some (.jump i) => .jump (locate p p[i]?)
  | some (.exec op tail) => .exec op (locate p (some tail))
  | some (.branch c yes no) => .branch c (locate p (some yes)) (locate p (some no))

def flatten (p : Program) : ROM where
  size := (controls p).length
  code := Vector.ofFn fun i => encode p (controls p)[i]
  start := locate p p[0]?
  stop := locate p none

theorem code_eq (p : Program) (i : Fin (flatten p).size) :
    (flatten p).code[i] = encode p (controls p)[i] := by
  exact Vector.get_ofFn (fun j : Fin (controls p).length => encode p (controls p)[j]) i

theorem code_locate {p : Program} {pc : Option Block} (h : pc ∈ controls p) :
    (flatten p).code[locate p pc] = encode p pc :=
  (code_eq p (locate p pc)).trans (congrArg (encode p) (getElem_locate h))

theorem stop_val (p : Program) : (flatten p).stop.val = 0 := by
  simp [flatten,locate,controls]

/-- Even an unreachable instruction can be a stop only at the head. -/
theorem stop_iff (p : Program) (i : Fin (flatten p).size) :
    (flatten p).code[i] = .stop ↔ i = (flatten p).stop := by
  rw [code_eq,Fin.ext_iff,stop_val]
  rcases i with ⟨_|j,h⟩
  · exact iff_of_true rfl rfl
  · simp only [Fin.getElem_fin,controls,List.getElem_cons_succ,List.getElem_map]
    have hj : j < (p.flatMap Block.nodes).length := by simpa [flatten,controls] using h
    cases (p.flatMap Block.nodes)[j] <;> simp [encode]

def project (p : Program) (x : Config b) : State (flatten p).size b :=
  ⟨locate p x.pc,x.file⟩

theorem project_entry (p : Program) (file : Store b) :
    project p (entry p 0 file) = ⟨(flatten p).start,file⟩ := rfl

theorem project_exit (p : Program) {x : Config b} (h : x.pc = none) :
    (project p x).pc = (flatten p).stop := by
  change locate p x.pc = locate p none
  rw [h]

theorem code_project {p : Program} {x : Config b} (hm : x.pc ∈ controls p) :
    (flatten p).code[(project p x).pc] = encode p x.pc :=
  code_locate hm

theorem project_safe {p : Program} {x : Config b} (hm : x.pc ∈ controls p)
    (h : Primitive.Safe x) : Safe (flatten p) (project p x) := by
  rw [Safe,code_project hm]
  rcases x with ⟨(_|(_|_|_)),file⟩ <;> exact h

theorem project_step {p : Program} {x : Config b} (hm : x.pc ∈ controls p)
    (h : Primitive.Safe x) : Step (flatten p) (project p x) (project p (tick p x)) := by
  rw [Step,code_project hm]
  rcases x with ⟨(_|(_|⟨op,tail⟩|⟨c,yes,no⟩)),file⟩
  · rfl
  · rfl
  · have hv : op.Valid file := h.2
    refine ⟨hv,?_⟩
    simp only [tick,dite_eq_left hv]
    rfl
  · cases hc : c.check file <;> simp [tick,encode,project,hc]

theorem project_reachable (p : Program) (pc : ℕ) (file : Store b) (i : ℕ)
    (h : Primitive.Safe ((tick p)^[i] (entry p pc file))) :
    let a := (tick p)^[i] (entry p pc file)
    Safe (flatten p) (project p a) ∧ Step (flatten p) (project p a) (project p (tick p a)) :=
  have hm := reachable_control p pc file i
  ⟨project_safe hm h,project_step hm h⟩

end Lumii.Driver.Addressed.Primitive.Flat
