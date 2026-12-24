import Mathlib

open scoped InnerProductSpace

namespace Lumii.Localize.Profile

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem chord_bound {p x y : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hα : -1 < ⟪p, x⟫_ℝ) (hy : y ∈ segment ℝ x p) :
    y ≠ 0 ∧ ‖y‖ * ⟪p, x⟫_ℝ ≤ ⟪p, y⟫_ℝ := by
  obtain ⟨s, t, hs, ht, hst, hy⟩ := hy
  have hxy : ⟪x, y⟫_ℝ = s + t * ⟪p, x⟫_ℝ := by
    rw [← hy, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hx, real_inner_comm p x, one_pow, mul_one]
  have hpy : ⟪p, y⟫_ℝ = s * ⟪p, x⟫_ℝ + t := by
    rw [← hy, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hp, one_pow, mul_one]
  constructor
  · have hpos : 0 < ⟪x + p, y⟫_ℝ := by
      rw [inner_add_left, hxy, hpy]
      calc
        0 < 1 + ⟪p, x⟫_ℝ := by linarith
        _ = (s + t) * (1 + ⟪p, x⟫_ℝ) := by rw [hst, one_mul]
        _ = _ := by ring
    rintro rfl
    simp at hpos
  · have hu : ⟪p, x⟫_ℝ ≤ 1 := by
      simpa [hp, hx] using (le_abs_self _).trans (abs_real_inner_le_norm p x)
    rw [hpy]
    rcases le_total 0 ⟪p, x⟫_ℝ with h | h
    · have hnorm : ‖y‖ ≤ 1 := by
        rw [← hy]
        simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht, hx, hp, hst]
          using norm_add_le (s • x) (t • p)
      calc
        _ ≤ 1 * ⟪p, x⟫_ℝ := mul_le_mul_of_nonneg_right hnorm h
        _ = s * ⟪p, x⟫_ℝ + t * ⟪p, x⟫_ℝ := by rw [← add_mul, hst]
        _ ≤ _ := add_le_add_right (mul_le_of_le_one_right ht hu) _
    · have hnorm : s + t * ⟪p, x⟫_ℝ ≤ ‖y‖ := by
        simpa [hx, hxy] using (le_abs_self _).trans (abs_real_inner_le_norm x y)
      have hsq : ⟪p, x⟫_ℝ ^ 2 ≤ 1 := by nlinarith
      calc
        _ ≤ (s + t * ⟪p, x⟫_ℝ) * ⟪p, x⟫_ℝ := mul_le_mul_of_nonpos_right hnorm h
        _ = s * ⟪p, x⟫_ℝ + t * ⟪p, x⟫_ℝ ^ 2 := by ring
        _ ≤ _ := add_le_add_right (mul_le_of_le_one_right ht hsq) _

theorem cap_connected [FiniteDimensional ℝ E] (hd : 2 ≤ Module.finrank ℝ E)
    (p : E) (hp : ‖p‖ = 1) (a : ℝ) :
    IsPreconnected {x : E | ‖x‖ = 1 ∧ a ≤ ⟪p, x⟫_ℝ} := by
  have hbound (x : E) (hx : ‖x‖ = 1) : -1 ≤ ⟪p, x⟫_ℝ ∧ ⟪p, x⟫_ℝ ≤ 1 :=
    abs_le.mp (by simpa [hp, hx] using abs_real_inner_le_norm p x)
  rcases le_or_gt a (-1) with ha | ha
  · have heq : {x : E | ‖x‖ = 1 ∧ a ≤ ⟪p, x⟫_ℝ} = Metric.sphere (0 : E) 1 := by
      ext x
      simp only [Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
      exact ⟨And.left, fun hx => ⟨hx, ha.trans (hbound x hx).1⟩⟩
    rw [heq]
    exact isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank hd) (0 : E) 1
  by_cases h : 1 < a
  · have heq : {x : E | ‖x‖ = 1 ∧ a ≤ ⟪p, x⟫_ℝ} = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun x ⟨hx, hax⟩ => h.not_ge (hax.trans (hbound x hx).2)
    rw [heq]
    exact isPreconnected_empty
  apply isPreconnected_of_forall p
  rintro x ⟨hx, hax⟩
  have hb := fun y (hy : y ∈ segment ℝ x p) => chord_bound hp hx (ha.trans_le hax) hy
  refine ⟨NormedSpace.normalize '' segment ℝ x p, ?_,
    ⟨p, right_mem_segment ℝ x p, NormedSpace.normalize_eq_self_of_norm_eq_one hp⟩,
    ⟨x, left_mem_segment ℝ x p, NormedSpace.normalize_eq_self_of_norm_eq_one hx⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hne, hle⟩ := hb y hy
    refine ⟨NormedSpace.norm_normalize hne, hax.trans ?_⟩
    rw [NormedSpace.normalize, real_inner_smul_right, le_inv_mul_iff₀ (norm_pos_iff.mpr hne)]
    exact hle
  · apply (convex_segment x p).isPreconnected.image
    exact (continuousOn_id.norm.inv₀ fun y hy => norm_ne_zero_iff.mpr (hb y hy).1).smul
      continuousOn_id

end Lumii.Localize.Profile
