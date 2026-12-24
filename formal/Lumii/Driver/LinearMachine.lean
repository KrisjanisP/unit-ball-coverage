import Lumii.ScoreBound.Forms
import Lumii.Driver.Coherence

/-! The fixed linear scores and the uniform machine attain the same optimum. -/

open Lumii.PlaneCut.Ram.Scan Lumii.Reduction Lumii.ScoreBound

namespace Lumii.Driver

theorem linear_unit_ball_machine (D : ℕ) (hD : 2 ≤ D) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p : Fin n → Vec D),
        ∃ (Q : WeightScript.Code (Vec D) (Fin n)) (F : Finset (Score (Fin n))),
          F.card ≤ Q.cost ∧ Q.cost ≤ C * (n + 1) ^ D ∧
          (∀ f ∈ F, ∃ g : (Fin n → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
          ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
            let z := Q.run w 0 (0, -1)
            z.2 = weight p w z.1 ∧
            (∀ y, weight p w y ≤ z.2) ∧
            RunsOn M (start () (fun i => (p i, w i)))
              (finish z.1 z.2 (covered p z.1))
              (C * (n + 1) ^ D) (C * (n + 1)) ∧
            (∀ f ∈ F, f w ≤ z.2) ∧
            (∃ f ∈ F, f w = z.2) := by
  obtain ⟨M, C, hC, hM⟩ := scheduled_unit_ball_machine D hD
  refine ⟨M, C, hC, fun n p => ?_⟩
  obtain ⟨Q, cQ, runQ⟩ := hM n p
  obtain ⟨F, cF, hF, runF⟩ := linear_score_forms Q
  refine ⟨Q, F, cF, cQ, hF, fun w hw => ?_⟩
  obtain ⟨he, hopt, hrun⟩ := runQ w hw
  obtain ⟨_, hle, hwin⟩ := runF w (0, -1)
  refine ⟨he, hopt, hrun, hle, hwin.resolve_left ?_⟩
  have hnonneg : 0 ≤ (Q.run w 0 (0, -1)).2 := by
    rw [he, weight]
    exact Finset.sum_nonneg fun i _ => ite_nonneg (hw i) le_rfl
  exact (lt_of_lt_of_le neg_one_lt_zero hnonneg).ne'

end Lumii.Driver
