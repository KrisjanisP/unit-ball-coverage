import Lumii.PlaneCut.Ram.Stack

namespace Lumii.PlaneCut.Ram
variable {n : ℕ}

private theorem single_above (v : Fin n → ℝ) (op : Inst n) (s t u : List ℝ)
    (h : run v [op] s = some t) : run v [op] (s ++ u) = some (t ++ u) := by
  cases op <;> obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ := s <;> cases h <;> rfl

/-- Successful code cannot read or change any extra words below its input. -/
theorem run_above (v : Fin n → ℝ) (p : List (Inst n)) (s t u : List ℝ)
    (h : run v p s = some t) : run v p (s ++ u) = some (t ++ u) := by
  induction p generalizing s with
  | nil => cases h; rfl
  | cons op p ih =>
    rw [← List.singleton_append,run_append] at h ⊢
    cases he : run v [op] s with
    | none => rw [he] at h; contradiction
    | some a =>
      rw [he,Option.bind_some] at h
      rw [single_above v op s a u he,Option.bind_some]
      exact ih a h

end Lumii.PlaneCut.Ram
