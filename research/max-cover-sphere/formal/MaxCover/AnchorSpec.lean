import Lumii.AnchorCoverage

/-!
Statement checks in the paper's unit-radius, three-dimensional coordinates.
Both scores below are written directly as counts of input indices.
-/

namespace MaxCover
open scoped InnerProductSpace

private abbrev Point₃ := EuclideanSpace ℝ (Fin 3)

example {n : ℕ} (p : Fin (n + 1) → Point₃) :
    ∃ (c : Point₃) (i : Fin (n + 1)), dist c (p i) = 1 ∧ ∀ y : Point₃,
      (Finset.univ.filter fun j => dist y (p j) ≤ 1).card ≤
        (Finset.univ.filter fun j => dist c (p j) ≤ 1).card := by
  simpa only [Lumii.closedBallDepth] using Lumii.exists_tight_closedBall_max p zero_le_one

private noncomputable def capCount {n : ℕ} (p : Fin n → Point₃) (i : Fin n) (u : Point₃) : ℕ :=
  (Finset.univ.filter fun j => ‖p j - p i‖ ^ 2 / 2 ≤ ⟪p j - p i, u⟫_ℝ).card

example {n : ℕ} (p U : Fin n → Point₃) (a : Fin n)
    (hu : ∀ i, ‖U i‖ = 1)
    (hcap : ∀ i v, ‖v‖ = 1 → capCount p i v ≤ capCount p i (U i))
    (hbest : ∀ i, capCount p i (U i) ≤ capCount p a (U a)) :
    (∀ y : Point₃, (Finset.univ.filter fun j => dist y (p j) ≤ 1).card ≤
      (Finset.univ.filter fun j => dist (p a + U a) (p j) ≤ 1).card) ∧
      (∀ j, dist (p a + U a) (p j) ≤ 1 ↔ ‖p j - p a‖ ^ 2 / 2 ≤ ⟪p j - p a, U a⟫_ℝ) := by
  exact Lumii.optimal_of_anchor_cap_maxima p zero_le_one U hu hcap a hbest

end MaxCover
