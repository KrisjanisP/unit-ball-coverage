import Lumii.Driver.SignedSchedule
import MaxCover.BoundarySpec

/-!
The opposite-side unit balls from `BoundarySpec` use one machine and script
for unit weights and all-zero weights. Each run reports its script's point.
-/

open Lumii.Driver Lumii.PlaneCut.Ram.Scan Lumii.Reduction
open scoped Classical

namespace MaxCover.SignedSpec
noncomputable section

def centers : Fin 2 → Vec 2 := fun _ => 0
def radii : Fin 2 → ℝ := fun _ => 1

theorem signed_machine_boundary :
    ∃ (M : Machine) (C : ℕ) (Q : Lumii.WeightScript.Code (Vec 2) (Fin 2)),
      0 < C ∧ Q.cost ≤ C * (2 + 1) ^ 2 ∧
      let z₁ := Q.run (fun _ => 1) 0 (0, -1)
      let z₀ := Q.run (fun _ => 0) 0 (0, -1)
      (‖z₁.1‖ = 1 ∧ z₁.2 = 2 ∧
        RunsOn M (start () (fun i => (centers i, radii i, BoundarySpec.signedSides i, (1 : ℝ))))
          (finish z₁.1 2 ([0, 1] : List (Fin 2))) (C * (2 + 1) ^ 2) (C * (2 + 1))) ∧
      (z₀.2 = 0 ∧ (∀ y, balls centers radii BoundarySpec.signedSides (fun _ => 0) y ≤ z₀.2) ∧
        RunsOn M (start () (fun i => (centers i, radii i, BoundarySpec.signedSides i, (0 : ℝ))))
          (finish z₀.1 0 ((List.finRange 2).filter (hits centers radii BoundarySpec.signedSides z₀.1)))
          (C * (2 + 1) ^ 2) (C * (2 + 1))) := by
  obtain ⟨M, C, hC, hM⟩ := linear_signed_ball_machine 2 le_rfl
  obtain ⟨Q, _, _, hcost, _, hQ⟩ :=
    hM 2 centers radii BoundarySpec.signedSides (fun _ => zero_le_one)
  let z₁ := Q.run (fun _ => 1) 0 (0, -1)
  let z₀ := Q.run (fun _ => 0) 0 (0, -1)
  obtain ⟨hscore₁, hopt₁, hrun₁, _, _⟩ := hQ (fun _ => 1) (fun _ => zero_le_one)
  obtain ⟨hscore₀, hopt₀, hrun₀, _, _⟩ := hQ (fun _ => 0) (fun _ => le_rfl)
  have hnorm : ‖z₁.1‖ = 1 :=
    (BoundarySpec.signed_optimal_iff z₁.1).mp (fun y => (hopt₁ y).trans_eq hscore₁)
  have hvalue₁ : z₁.2 = 2 :=
    hscore₁.trans ((BoundarySpec.signedScore_eq_two_iff z₁.1).mpr hnorm)
  have hlabels : (List.finRange 2).filter (hits centers radii BoundarySpec.signedSides z₁.1) =
      [0, 1] := by
    rw [show List.finRange 2 = [0, 1] by decide]
    simp [hits, ballHit, centers, radii, BoundarySpec.signedSides, hnorm]
  have hvalue₀ : z₀.2 = 0 := hscore₀.trans (by simp [balls])
  rw [hvalue₁, hlabels] at hrun₁
  rw [hvalue₀] at hrun₀
  exact ⟨M, C, Q, hC, hcost, ⟨hnorm, hvalue₁, hrun₁⟩, ⟨hvalue₀, hopt₀, hrun₀⟩⟩

end
end MaxCover.SignedSpec
