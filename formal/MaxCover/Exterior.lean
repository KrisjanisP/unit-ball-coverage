import Lumii.StereographicCaps
import Lumii.Reduction.BallRim

/-! Existence of an exterior stereographic witness among the six signed unit axes. -/

namespace MaxCover.Exterior

open Lumii.SphereChart Lumii.Reduction
open scoped InnerProductSpace
noncomputable section

/-- Positive (`true`) or negative (`false`) `j`-th coordinate unit vector in `ℝ³`. -/
def site (j : Fin 3) (s : Bool) : Space :=
  if s then EuclideanSpace.single j (1 : ℝ) else -EuclideanSpace.single j (1 : ℝ)

private lemma norm_site (j : Fin 3) (s : Bool) : ‖site j s‖ = 1 := by
  cases s <;> simp [site]

private lemma inner_site (j : Fin 3) (s : Bool) (u : Space) :
    ⟪site j s, u⟫_ℝ = if s then u j else -u j := by
  cases s <;> simp [site, EuclideanSpace.inner_single_left]

theorem exterior_witness (H : Space →ₗᵢ[ℝ] Space) :
    ∃ (j : Fin 3) (s : Bool),
      let a : Space := H (ballNormal 0 1 (site j s) true)
      let b : ℝ := ballThreshold 0 1 (site j s) 1 true
      |b| < ‖a‖ ∧ b < a 2 ∧ 0 < radiusSq a b ∧
        ∀ x : Plane, b ≤ ⟪a, lift x⟫_ℝ ↔ radiusSq a b ≤ ‖x - circleCenter a b‖ ^ 2 := by
  obtain ⟨u, hu⟩ := H.toLinearMap.surjective_of_injective H.injective north
  change H u = north at hu
  have hu_norm : ‖u‖ = 1 := by
    rw [← H.norm_map u, hu, norm_north]
  have hsq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [hu_norm] using (norm_sq_space u).symm
  have hex : ∃ j : Fin 3, (1 / 2 : ℝ) < |u j| := by
    by_contra h
    have hle : ∀ j : Fin 3, u j ^ 2 ≤ 1 / 4 := fun j => by
      have hj : |u j| ≤ 1 / 2 := le_of_not_gt fun hgt => h ⟨j, hgt⟩
      calc
        u j ^ 2 = |u j| ^ 2 := (sq_abs _).symm
        _ ≤ (1 / 2 : ℝ) ^ 2 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hj
        _ = 1 / 4 := by norm_num
    linarith [hsq, hle 0, hle 1, hle 2]
  obtain ⟨j, hj⟩ := hex
  have hsite : ∃ s : Bool, (1 / 2 : ℝ) < ⟪site j s, u⟫_ℝ := by
    rcases le_or_gt 0 (u j) with h0 | h0
    · refine ⟨true, ?_⟩
      simpa [inner_site, abs_of_nonneg h0] using hj
    · refine ⟨false, ?_⟩
      simpa [inner_site, abs_of_neg h0] using hj
  obtain ⟨s, hs⟩ := hsite
  refine ⟨j, s, ?_⟩
  intro a b
  have ha : a = H ((2 : ℝ) • site j s) := by
    simp [a, ballNormal]
  have ha_norm : ‖a‖ = 2 := by
    rw [ha, H.norm_map, norm_smul, norm_site, Real.norm_eq_abs]
    norm_num
  have hb : b = 1 := by
    simp [b, ballThreshold, norm_site]
  have ha2 : a 2 = 2 * ⟪site j s, u⟫_ℝ := by
    rw [← inner_north a, ← hu, ha, H.inner_map_map, real_inner_smul_left]
  have hreg : |b| < ‖a‖ := by
    rw [hb, ha_norm]
    norm_num
  have hgt : b < a 2 := by
    rw [hb, ha2]
    linarith
  refine ⟨hreg, hgt, radiusSq_pos a b hreg (ne_of_gt hgt), fun x => ?_⟩
  rw [cap_lift_iff_side a b (ne_of_gt hgt) x]
  simp [side, not_lt_of_gt hgt]

end
end MaxCover.Exterior
