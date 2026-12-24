import Lumii.Driver.FlatPlacement
import Lumii.ScoreBound.Ordered

/-! The flat ROM returns the first maximizing offer of a geometry-dependent
weight script. The offer order belongs to the script, not to a ROM trace. -/

open Lumii.PlaneCut.Ram.Scan Lumii.Reduction Lumii.ScoreBound

namespace Lumii.Driver.Addressed.Primitive.Flat

theorem ordered_unit_ball (D : ℕ) (hD : 2 ≤ D) :
    ∃ (p : ROM) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (a : Fin n → Vec D),
        ∃ (Q : WeightScript.Code (Vec D) (Fin n)) (L : List (Vec D × ((Fin n → ℝ) →ₗ[ℝ] ℝ))),
          L.length ≤ Q.cost ∧ Q.cost ≤ C * (n + 1) ^ D ∧
          (∀ w, ScoreBound.offers Q w 0 = L.map (fun q => (q.1, q.2 w))) ∧
          ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
            let z := Q.run w 0 (0, -1)
            z.2 = weight a w z.1 ∧
            (∀ y, weight a w y ≤ z.2) ∧
            Flat.Runs p (start () (fun i => (a i, w i)))
              (finish z.1 z.2 (covered a z.1))
              (23 * (C * (n + 1) ^ D)) (C * (n + 1)) ∧
            ∃ l r : List (Vec D × ((Fin n → ℝ) →ₗ[ℝ] ℝ)), ∃ x g,
              L = l ++ (x, g) :: r ∧ z = (x, g w) ∧
              (∀ q ∈ l, q.2 w < z.2) ∧ (∀ q ∈ r, q.2 w ≤ z.2) := by
  obtain ⟨M, C, hC, hM⟩ := Lumii.Driver.linear_unit_ball_machine D hD
  refine ⟨flatten (compile M), C, hC, fun n a => ?_⟩
  obtain ⟨Q, _, _, cQ, _, hQ⟩ := hM n a
  obtain ⟨L, cL, hL, hfirst⟩ := ordered_offers Q
  refine ⟨Q, L, cL, cQ, hL, fun w hw => ?_⟩
  obtain ⟨he, hopt, hrun, _⟩ := hQ w hw
  have hnonneg : 0 ≤ (Q.run w 0 (0, -1)).2 := by
    rw [he, weight]
    exact Finset.sum_nonneg fun i _ => ite_nonneg (hw i) le_rfl
  exact ⟨he, hopt, Flat.compiled hrun, (hfirst w (0, -1)).2 (neg_one_lt_zero.trans_le hnonneg)⟩

theorem ordered_signed_ball (D : ℕ) (hD : 2 ≤ D) :
    ∃ (p : ROM) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (a : Fin n → Vec D) (r : Fin n → ℝ) (s : Fin n → Bool),
        (∀ i, 0 ≤ r i) →
        ∃ (Q : WeightScript.Code (Vec D) (Fin n)) (L : List (Vec D × ((Fin n → ℝ) →ₗ[ℝ] ℝ))),
          L.length ≤ Q.cost ∧ Q.cost ≤ C * (n + 1) ^ D ∧
          (∀ w, ScoreBound.offers Q w 0 = L.map (fun q => (q.1, q.2 w))) ∧
          ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
            let z := Q.run w 0 (0, -1)
            z.2 = balls a r s w z.1 ∧
            (∀ y, balls a r s w y ≤ z.2) ∧
            Flat.Runs p (start () (fun i => (a i, r i, s i, w i)))
              (finish z.1 z.2 ((List.finRange n).filter (hits a r s z.1)))
              (23 * (C * (n + 1) ^ D)) (C * (n + 1)) ∧
            ∃ l r : List (Vec D × ((Fin n → ℝ) →ₗ[ℝ] ℝ)), ∃ x g,
              L = l ++ (x, g) :: r ∧ z = (x, g w) ∧
              (∀ q ∈ l, q.2 w < z.2) ∧ (∀ q ∈ r, q.2 w ≤ z.2) := by
  obtain ⟨M, C, hC, hM⟩ := Lumii.Driver.linear_signed_ball_machine D hD
  refine ⟨flatten (compile M), C, hC, fun n a r s hr => ?_⟩
  obtain ⟨Q, _, _, cQ, _, hQ⟩ := hM n a r s hr
  obtain ⟨L, cL, hL, hfirst⟩ := ordered_offers Q
  refine ⟨Q, L, cL, cQ, hL, fun w hw => ?_⟩
  obtain ⟨he, hopt, hrun, _⟩ := hQ w hw
  have hnonneg : 0 ≤ (Q.run w 0 (0, -1)).2 := by
    rw [he]
    exact balls_nonneg a r s hw _
  exact ⟨he, hopt, Flat.compiled hrun, (hfirst w (0, -1)).2 (neg_one_lt_zero.trans_le hnonneg)⟩

end Lumii.Driver.Addressed.Primitive.Flat
