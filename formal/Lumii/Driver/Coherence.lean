import Lumii.Driver.Unit
import Lumii.Driver.Threshold

/-! A geometry-only schedule and the uniform machine return the same answer. -/

open Lumii.PlaneCut.Ram.Scan Lumii.Reduction

namespace Lumii.Driver
noncomputable section
open scoped Classical

private structure Weighted (D : ℕ) where
  n : ℕ
  p : Fin n → Vec D
  w : Fin n → ℝ
  hw : ∀ i, 0 ≤ w i

theorem scheduled_unit_ball_machine (D : ℕ) (hD : 2 ≤ D) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p : Fin n → Vec D),
        ∃ Q : WeightScript.Code (Vec D) (Fin n),
          Q.cost ≤ C * (n + 1) ^ D ∧
          ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
            let z := Q.run w 0 (0, -1)
            z.2 = weight p w z.1 ∧
            (∀ y, weight p w y ≤ z.2) ∧
            RunsOn M (start () (fun i => (p i, w i)))
              (finish z.1 z.2 (covered p z.1))
              (C * (n + 1) ^ D) (C * (n + 1)) := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 2 := ⟨D - 2, by omega⟩
  let X := Weighted (d + 2)
  let b (x : X) (i : Fin x.n) := (x.p i, x.w i)
  let view := fun t : Σ x : X, Fin x.n => ((), b t.1 t.2)
  have i := (Circuit.refl view).snd
  obtain ⟨M, C₁, hC₁, hM⟩ := compile (n := fun x : X => x.n) d (blank X) b
    (fun x => x.p) (fun _ _ => 1) (fun _ _ => true) (fun x => x.w) (fun x => x.hw)
    (i.fst.pair ((Circuit.one view).pair ((Circuit.bool view true).pair i.snd)))
  obtain ⟨N, hN⟩ := exists_nat_ge ((WeightScript.planFactor + 8) * ((4 + 3 * d : ℕ) : ℝ))
  refine ⟨M, C₁ + N, by omega, fun n p => ?_⟩
  obtain ⟨Q, hQcost, hQrun⟩ :=
    answer_schedule d p (fun _ => 1) (fun _ => true) (fun _ => zero_le_one)
  have hQreal : (Q.cost : ℝ) ≤ ((N * (n + 1) ^ (d + 2) : ℕ) : ℝ) := by
    push_cast
    exact hQcost.trans (mul_le_mul_of_nonneg_right hN (by positivity))
  have hQnat : Q.cost ≤ N * (n + 1) ^ (d + 2) := by
    exact_mod_cast hQreal
  refine ⟨Q, hQnat.trans (Nat.mul_le_mul_right _ (by omega)), fun w hw => ?_⟩
  dsimp only
  let a := answer d p (fun _ => 1) (fun _ => true) w
  rw [show Q.run w 0 (0, -1) = a from hQrun w hw]
  have he : balls p (fun _ => 1) (fun _ => true) w = weight p w := by
    funext y
    simp [weight, balls, ballHit]
  have hf : (List.finRange n).filter (hits p (fun _ => 1) (fun _ => true) a.1) =
      covered p a.1 := by
    unfold hits covered
    congr 1
  have hspec : a.2 = weight p w a.1 ∧ ∀ y, weight p w y ≤ a.2 := by
    rw [← he]
    exact answer_spec d p (fun _ => 1) (fun _ => true) w (fun _ => zero_le_one) hw
  have hrun : RunsOn M (start () (fun i => (p i, w i)))
      (finish a.1 a.2 (covered p a.1)) (C₁ * (n + 1) ^ (d + 2)) (C₁ * (n + 1)) := by
    rw [← hf]
    exact hM ⟨n, p, w, hw⟩
  exact ⟨hspec.1, hspec.2, hrun.mono
    (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul_right _ (by omega))⟩

end
end Lumii.Driver
