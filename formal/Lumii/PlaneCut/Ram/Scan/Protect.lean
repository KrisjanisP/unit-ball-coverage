import Lumii.PlaneCut.Ram.Scan

namespace Lumii.PlaneCut.Ram.Scan

def avoids : Ins → Prop
  | .push a | .pop a _ => a ≠ 2
  | _ => True

theorem code_avoids (a : ℕ) : ∀ op ∈ code a, avoids op := by
  simp only [code, List.forall_mem_append]
  refine ⟨?_, ?_, ?scalar, ?_, ?_, ?_, ?_⟩
  case scalar =>
    intro op h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    trivial
  all_goals simp [fetch, test, omitRow, keepRow, drain, avoids]

private theorem act_tape_preserved (x : Mem) {op : Ins} (h : avoids op) :
    (Device.act op x).tape 2 = x.tape 2 := by
  cases op with
  | scalar op =>
    simp only [Device.act]
    split <;> rfl
  | save i =>
    simp only [Device.act]
    split <;> rfl
  | push a =>
    have ha : a ≠ 2 := h
    simp only [Device.act]
    split
    · rfl
    · exact Function.update_of_ne (Ne.symm ha) _ _
  | pop a e =>
    have ha : a ≠ 2 := h
    simp only [Device.act]
    split
    · rfl
    · exact Function.update_of_ne (Ne.symm ha) _ _
  | branch e =>
    simp only [Device.act]
    split <;> rfl
  | jump target => rfl

private theorem step_tape_preserved (M : Machine)
    (h : ∀ op ∈ M.rom, avoids op) (x : Mem) :
    (M.step x).tape 2 = x.tape 2 := by
  unfold Device.step
  split
  · rfl
  · rename_i op he
    exact act_tape_preserved x (h op (List.mem_of_getElem? he))

theorem iterate_tape_preserved (M : Machine) (h : ∀ op ∈ M.rom, avoids op)
    (x : Mem) (i : ℕ) : (M.step^[i] x).tape 2 = x.tape 2 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', step_tape_preserved M h, ih]

/-- Every step of the standalone child scan leaves the caller's tape unchanged. -/
theorem tape_preserved (x : Mem) (i : ℕ) :
    (((⟨code 0⟩ : Machine).step^[i] x).tape 2) = x.tape 2 :=
  iterate_tape_preserved ⟨code 0⟩ (code_avoids 0) x i

end Lumii.PlaneCut.Ram.Scan
