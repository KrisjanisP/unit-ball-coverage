import Lumii.Driver.ArrayStep
import Lumii.Driver.StepEquiv

/-!
Use the same finite ROM and count one addressed transition per
instruction. The representation relation forgets the contents of
unused cells. After exit even those cells remain unchanged.
-/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver.Addressed
noncomputable section

def load (x : Mem) (unused : ℕ → ℝ) : State :=
  ⟨x.pc,x.reg,Bank.pack (view x).piles unused⟩

theorem decode_load (x : Mem) (unused : ℕ → ℝ) :
    (load x unused).decode = view x := by
  simp only [load,State.decode,Bank.unpack_pack,view]

theorem decode_step (M : Machine) {x : State} {y : Mem} (h : x.decode = view y) :
    (step M x).decode = view (M.step y) := by
  have hp : x.pc = y.pc := congrArg Logical.pc h
  simp only [step,execute,Device.step,hp]
  cases M.rom[y.pc]? with
  | none => exact h
  | some op => exact (decode_act op x).trans ((congrArg (logicalAct op) h).trans (logical_spec op y))

theorem decode_run (M : Machine) {x : State} {y : Mem} (h : x.decode = view y) (i : ℕ) :
    ((step M)^[i] x).decode = view (M.step^[i] y) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact decode_step M ih

theorem fits_width {x : State} {y : Mem} (h : x.decode = view y)
    {b : ℕ} (hw : y.width ≤ b) : x.Fits b := by
  intro a
  rw [← Bank.unpack_length]
  change ((x.decode.piles a).length ≤ b)
  rw [h]
  simp only [Store.width] at hw
  cases a with
  | none =>
    change y.data.length ≤ b
    omega
  | some a =>
    change (y.tape a).length ≤ b
    have := Finset.single_le_sum (f := fun i => (y.tape i).length)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ a)
    omega

def ArrayRuns (M : Machine) (u v : Stacks) (t b : ℕ) : Prop :=
  ∀ x : State, x.decode = view (u.store 0 (fun _ => 0)) →
    (∃ j ≤ t, ∃ w, ((step M)^[j] x).decode = view (v.store M.rom.length w) ∧
      ∀ i ≥ j, (step M)^[i] x = (step M)^[j] x) ∧
    ∀ i, let z := (step M)^[i] x
         z.Fits b ∧ (execute M z).Safe b

/-- Every bounded run admits the same time bound with at most four
data reads and one data write per transition, all below address `4*b`.
The array machine does not take `b` as an input. -/
theorem simulate {M : Machine} {u v : Stacks} {t b : ℕ} (h : RunsOn M u v t b) :
    ArrayRuns M u v t b := by
  intro x hx
  have fit (i : ℕ) := fits_width (decode_run M hx i) (h.2 i)
  refine ⟨?_,fun i => ⟨fit i,step_safe M _ (fit i) ?_⟩⟩
  · obtain ⟨j,hj,hstop⟩ := h.1
    obtain ⟨w,hw⟩ := hstop j le_rfl
    have hd := (decode_run M hx j).trans (congrArg view hw)
    refine ⟨j,hj,w,hd,?_⟩
    have hp : ((step M)^[j] x).pc = M.rom.length := congrArg Logical.pc hd
    have fixed : step M ((step M)^[j] x) = (step M)^[j] x := by
      simp only [step,execute,hp,List.getElem?_eq_none le_rfl]
    intro i hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm,Function.iterate_add_apply]
    exact Function.iterate_fixed fixed k
  · simpa only [Function.iterate_succ_apply'] using fit (i+1)

end
end Lumii.Driver.Addressed
