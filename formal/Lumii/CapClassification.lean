import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
Which labels of a closed halfspace can cover a point of the unit sphere?
Full and singleton caps have quite different roles in a depth search.
The endpoint conventions also handle a zero normal.
-/

open scoped InnerProductSpace

namespace Lumii.SphereDepth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unique point of a positive-threshold tangent cap with nonzero normal `a`. -/
noncomputable def tip (a : E) : E := ‖a‖⁻¹ • a

theorem norm_tip {a : E} (ha : a ≠ 0) : ‖tip a‖ = 1 := by
  simp [tip, norm_smul, norm_ne_zero_iff.mpr ha]

private theorem inner_bounds (a : E) {u : E} (hu : ‖u‖ = 1) :
    -‖a‖ ≤ ⟪a, u⟫_ℝ ∧ ⟪a, u⟫_ℝ ≤ ‖a‖ := by
  have hl := real_inner_le_norm (-a) u
  rw [inner_neg_left, norm_neg, hu, mul_one] at hl
  exact ⟨by linarith, by simpa [hu] using real_inner_le_norm a u⟩

theorem singleton_cap_iff {a u : E} (ha : a ≠ 0) (hu : ‖u‖ = 1) :
    ‖a‖ ≤ ⟪a, u⟫_ℝ ↔ u = tip a := by
  have he : ⟪a, u⟫_ℝ = ‖a‖ ↔ tip a = u := by
    simpa [tip, hu, one_div] using
      (inner_eq_norm_mul_iff_div (𝕜 := ℝ) (x := a) (y := u) ha)
  exact ⟨fun h => (he.mp (le_antisymm (inner_bounds a hu).2 h)).symm,
    fun h => (he.mpr h.symm).ge⟩

/-- A covered label is full, is a regular cap covering `u`, or has `u` as
its singleton point. The omitted fourth case is an empty cap. -/
theorem cap_iff_cases (a : E) (b : ℝ) {u : E} (hu : ‖u‖ = 1) :
    b ≤ ⟪a, u⟫_ℝ ↔ b ≤ -‖a‖ ∨ (|b| < ‖a‖ ∧ b ≤ ⟪a, u⟫_ℝ) ∨
      (a ≠ 0 ∧ b = ‖a‖ ∧ u = tip a) := by
  obtain ⟨hl, hr⟩ := inner_bounds a hu
  constructor
  · intro hc
    by_cases hf : b ≤ -‖a‖
    · exact Or.inl hf
    · by_cases hs : b < ‖a‖
      · exact Or.inr (Or.inl ⟨abs_lt.mpr ⟨lt_of_not_ge hf, hs⟩, hc⟩)
      · have hb := le_antisymm (hc.trans hr) (le_of_not_gt hs)
        have ha : a ≠ 0 := by rintro rfl; simp_all
        exact Or.inr (Or.inr ⟨ha, hb, (singleton_cap_iff ha hu).mp (hb ▸ hc)⟩)
  · rintro (hf | ⟨_, hc⟩ | ⟨ha, rfl, ht⟩)
    · exact hf.trans hl
    · exact hc
    · exact (singleton_cap_iff ha hu).mpr ht

end Lumii.SphereDepth
