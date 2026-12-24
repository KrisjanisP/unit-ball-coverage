import Lumii.Driver.LinearMachine

/-! The signed-ball script and the uniform machine return the same point, even at ties. -/

open Lumii.PlaneCut.Ram.Scan Lumii.Reduction Lumii.ScoreBound

namespace Lumii.Driver
noncomputable section
open scoped Classical

private structure SignedRows (D : ℕ) where
  n : ℕ
  p : Fin n → Vec D
  r : Fin n → ℝ
  s : Fin n → Bool
  w : Fin n → ℝ
  hw : ∀ i, 0 ≤ w i

theorem linear_signed_ball_machine (D : ℕ) (hD : 2 ≤ D) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p : Fin n → Vec D) (r : Fin n → ℝ) (s : Fin n → Bool),
        (∀ i, 0 ≤ r i) →
        ∃ (Q : WeightScript.Code (Vec D) (Fin n)) (F : Finset (Score (Fin n))),
          F.card ≤ Q.cost ∧ Q.cost ≤ C * (n + 1) ^ D ∧
          (∀ f ∈ F, ∃ g : (Fin n → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
          ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
            let z := Q.run w 0 (0, -1)
            z.2 = balls p r s w z.1 ∧
            (∀ y, balls p r s w y ≤ z.2) ∧
            RunsOn M (start () (fun i => (p i, r i, s i, w i)))
              (finish z.1 z.2 ((List.finRange n).filter (hits p r s z.1)))
              (C * (n + 1) ^ D) (C * (n + 1)) ∧
            (∀ f ∈ F, f w ≤ z.2) ∧
            (∃ f ∈ F, f w = z.2) := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 2 := ⟨D - 2, by omega⟩
  let X := SignedRows (d + 2)
  let b := ballRows (fun x : X => x.p) (fun x => x.r) (fun x => x.s) (fun x => x.w)
  have i := Circuit.refl (fun t : Σ x : X, Fin x.n => ((), b t.1 t.2))
  obtain ⟨M, C₁, hC₁, hM⟩ := compile (n := fun x : X => x.n) d (blank X) b
    (fun x => x.p) (fun x => x.r) (fun x => x.s) (fun x => x.w) (fun x => x.hw) i.snd
  obtain ⟨N, hN⟩ := exists_nat_ge ((WeightScript.planFactor + 8) * ((4 + 3 * d : ℕ) : ℝ))
  refine ⟨M, C₁ + N, by omega, fun n p r s hr => ?_⟩
  obtain ⟨Q, hQcost, hQrun⟩ := answer_schedule d p r s hr
  have hQreal : (Q.cost : ℝ) ≤ ((N * (n + 1) ^ (d + 2) : ℕ) : ℝ) := by
    push_cast
    exact hQcost.trans (mul_le_mul_of_nonneg_right hN (by positivity))
  have hQnat : Q.cost ≤ N * (n + 1) ^ (d + 2) := by
    exact_mod_cast hQreal
  obtain ⟨F, cF, hF, runF⟩ := linear_score_forms Q
  refine ⟨Q, F, cF, hQnat.trans (Nat.mul_le_mul_right _ (by omega)), hF, fun w hw => ?_⟩
  obtain ⟨_, hle, hwin⟩ := runF w (0, -1)
  have hspec := answer_spec d p r s w hr hw
  have ha : Q.run w 0 (0, -1) = answer d p r s w := hQrun w hw
  dsimp only
  have hnonneg : 0 ≤ (Q.run w 0 (0, -1)).2 := by
    rw [ha, hspec.1]
    exact balls_nonneg p r s hw _
  have hrun : RunsOn M (start () (fun i => (p i, r i, s i, w i)))
      (finish (answer d p r s w).1 (answer d p r s w).2
        ((List.finRange n).filter (hits p r s (answer d p r s w).1)))
      (C₁ * (n + 1) ^ (d + 2)) (C₁ * (n + 1)) :=
    hM ⟨n, p, r, s, w, hw⟩
  refine ⟨?_, ?_, ?_, hle, hwin.resolve_left (lt_of_lt_of_le neg_one_lt_zero hnonneg).ne'⟩
  · rw [ha]
    exact hspec.1
  · rw [ha]
    exact hspec.2
  · rw [ha]
    exact hrun.mono
      (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ (by omega))

end
end Lumii.Driver
