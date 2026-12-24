import Lumii.Driver.Lanes

/-!
An addressed transition reads at most four words of the interleaved
array, executes one instruction and writes at most one word. The
returned addresses describe this transition only; no trace is stored.
-/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver.Addressed
noncomputable section

structure State where
  pc : ℕ
  reg : Reg
  bank : Bank

def State.decode (x : State) : Logical := ⟨x.pc,x.reg,x.bank.unpack⟩

def State.Fits (x : State) (b : ℕ) := ∀ a, x.bank.top a ≤ b

structure Transition where
  next : State
  reads : List ℕ
  store : Option (ℕ × ℝ)

def Transition.Safe (u : Transition) (b : ℕ) : Prop :=
  u.reads.length ≤ 4 ∧ (∀ i ∈ u.reads, i < 4*b) ∧
    ∀ i w, u.store = some (i,w) → i < 4*b

def act (op : Ins) (x : State) : Transition :=
  let a := src op
  let k := count op (x.bank.top a)
  let rd := x.bank.addresses a k
  let c := evaluate op x.pc x.reg (rd.map x.bank.mem)
  let h := x.bank.pop a k
  ⟨⟨c.pc,c.reg,h.push c.out⟩,rd,h.write c.out⟩

def execute (M : Machine) (x : State) : Transition :=
  match M.rom[x.pc]? with
  | some op => act op x
  | none => ⟨x,[],none⟩

def step (M : Machine) (x : State) := (execute M x).next

theorem decode_act (op : Ins) (x : State) :
    (act op x).next.decode = logicalAct op x.decode := by
  have hk := (count_le op (x.bank.top (src op))).1
  simp only [act,State.decode,logicalAct,Bank.unpack_length,Bank.unpack_push,
    Bank.unpack_pop,Bank.read_top _ _ hk]

private theorem write_lt (h : Bank) (o : Output) {b : ℕ}
    (hb : ∀ a, (h.push o).top a ≤ b) (i : ℕ) (v : ℝ)
    (he : h.write o = some (i,v)) : i < 4*b := by
  rcases o with _ | ⟨a,w⟩
  · contradiction
  · simp only [Bank.write,Option.some.injEq,Prod.mk.injEq] at he
    rw [← he.1]
    apply cell_lt
    apply Nat.lt_of_succ_le
    simpa only [Bank.push,Function.update_self] using hb a

/-- Every read lies in a pre-state stack. The only possible write
lies in a post-state stack, even when a pop and push use one lane. -/
theorem step_safe (M : Machine) (x : State) {b : ℕ}
    (h : x.Fits b) (h' : (step M x).Fits b) : (execute M x).Safe b := by
  cases he : M.rom[x.pc]? with
  | none => simp [execute,he,Transition.Safe]
  | some op =>
    simp only [step,execute,he] at h' ⊢
    have hc := count_le op (x.bank.top (src op))
    refine ⟨?_,?_,write_lt _ _ h'⟩
    · simpa only [act,Bank.addresses,List.length_map,List.length_range] using hc.2
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have hu := List.mem_range.mp hj
      have ht := h (src op)
      apply cell_lt
      omega

theorem active_lt (x : State) {b : ℕ} (h : x.Fits b) (a : Lane) {j : ℕ}
    (hj : j < x.bank.top a) : cell a j < 4*b := cell_lt a (hj.trans_le (h a))

end
end Lumii.Driver.Addressed
