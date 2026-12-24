import Lumii.PlaneCut.Control.Initialize
import Lumii.PlaneCut.Control.Layout
import Lumii.PlaneCut.Control.Insert

/-!
Splice the bounded initialization trace into the controller. Starting
the traversal at the grouped root skips its reference `.start` call.
-/

namespace Lumii.PlaneCut.Control.Boot
noncomputable section
open Input

variable (P : Program)

/-- The machine never enters the abstract controller's grouped-start
case, including on the empty input. -/
theorem no_start (L M : List Row) (i : ℕ) (x : CPU)
    (h : (next P)^[i] (start L) = .live x) : x.state.1 ≠ .start M := by
  cases i with
  | zero => cases h
  | succ i =>
    rw [Function.iterate_succ_apply'] at h
    generalize (next P)^[i] (start L) = y at h
    cases y <;> simp only [next] at h
    all_goals try (split at h)
    all_goals try (split at h)
    all_goals cases h
    all_goals first | exact CPU.no_start P _ _ | simp [CPU.load,halt]

theorem live_iterate (x : CPU) (i : ℕ) :
    (next P)^[i] (.live x) = .live ((CPU.cycle P)^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih,next,Function.iterate_succ_apply']

private theorem after_start (L : List Row) :
    let r := P.execute L
    Trip (next P) width (.live (CPU.load (tick P (beginAt L)))) (.live (CPU.load (halt r)))
      (5253*(2*r.spent)) (32*r.space+57) := by
  have he (i : ℕ) :
      (next P)^[i] (.live (CPU.load (tick P (beginAt L)))) =
        .live ((CPU.cycle P)^[i+1] (CPU.load (beginAt L))) := by
    rw [live_iterate,Function.iterate_succ_apply]; rfl
  obtain ⟨k,hk,halted,hw⟩ := CPU.execute P L
  refine ⟨k,hk,by rw [he,halted _ (by omega)],?_⟩
  intro i _
  rw [he,width]
  exact (Nat.add_le_add_left (hw (i+1)) 1).trans (by omega)

/-- The first term covers grouping, root scans and the ratio loop.
The second term covers the DFS, including scalar child instructions. -/
theorem execute (L : List Row) :
    let r := P.execute L
    ∃ k ≤ 7*(L.length+1)^2 + 5253*(2*r.spent),
      (∀ i ≥ k, (next P)^[i] (start L) = .live (CPU.load (halt r))) ∧
      ∀ i, ((next P)^[i] (start L)).words.length ≤ 24+10*L.length+(32*r.space+57) := by
  have h := ((group_spec P L).join (initialize_spec P L)).join (after_start P L)
  obtain ⟨k,hk,he,hw⟩ := h.extend rfl
  refine ⟨k,hk.trans ?_,he,?_⟩
  · apply Nat.add_le_add_right
    nlinarith
  · intro i
    rw [words_length]
    exact (hw i).trans (by omega)

end
end Lumii.PlaneCut.Control.Boot
