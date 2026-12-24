import Lumii.Facet.Chart
import Lumii.Facet.Rays

/-! Closed and open peripheral caps in the clockwise ray chart. -/

namespace Lumii.Facet

open Lumii.SphereChart

private theorem ray_quadratic (p : Plane) (s : ℝ) :
    (dist (ray s) p ^ 2 - 1) * (1 + s ^ 2) =
      (‖p‖ ^ 2 + 2 * p 0) * s ^ 2 + 4 * p 1 * s + (‖p‖ ^ 2 - 2 * p 0) := by
  rw [dist_eq_norm, norm_sq_plane, norm_sq_plane]
  simp only [PiLp.sub_apply, ray, pt_zero, pt_one]
  field_simp
  ring

private theorem peripheral_mem_span {i : Fin 5} {s : ℝ}
    (hs : dist (ray s) (peripheral i) ≤ 1) : s ∈ Set.Ioo (-span) span := by
  have hx : -399/400 < ray s 0 := by
    by_contra! h
    have he := directions_disjoint (norm_ray s).le (i := none) (j := some i)
      ((added_iff (norm_ray s)).mpr h) hs
    cases he
  have hmem : ray s ∈ ray '' Set.Ioo (-span) span := by
    rw [ray_image_open]
    exact ⟨norm_ray s, hx⟩
  obtain ⟨t, ht, he⟩ := hmem
  exact ray_injective he ▸ ht

/-- Each peripheral disk cuts out a nondegenerate interval strictly between the anchors.
The same endpoints describe both closed and strict membership. -/
theorem peripheral_interval (i : Fin 5) :
    ∃ a b : ℝ, -span < a ∧ a < b ∧ b < span ∧
      (∀ s : ℝ, dist (ray s) (peripheral i) ≤ 1 ↔ s ∈ Set.Icc a b) ∧
      (∀ s : ℝ, dist (ray s) (peripheral i) < 1 ↔ s ∈ Set.Ioo a b) := by
  let p := peripheral i
  let q := ‖p‖ ^ 2
  let A := q + 2 * p 0
  let B := 4 * p 1
  let C := q - 2 * p 0
  have hA : 0 < A := by
    unfold A q p
    fin_cases i <;> norm_num [peripheral, norm_sq_plane]
  have hq : 2 < q := off_norm_sq_gt_two (some i)
  have hp : ‖p‖ < 2 := off_norm_lt_two (some i)
  have hD : 0 < B ^ 2 - 4 * A * C := by
    have hd : B ^ 2 - 4 * A * C = 4 * q * (4 - q) := by
      unfold B A C q
      rw [norm_sq_plane]
      ring
    rw [hd]
    have hq' : q < 4 := by
      unfold q
      nlinarith only [hp, norm_nonneg p]
    exact mul_pos (by linarith only [hq]) (sub_pos.mpr hq')
  let r := Real.sqrt (B ^ 2 - 4 * A * C)
  have hr : 0 < r := Real.sqrt_pos_of_pos hD
  have hsq (s : ℝ) : (dist (ray s) p ^ 2 - 1) * ((1 + s ^ 2) * (4 * A)) =
      (2 * A * s + B) ^ 2 - r ^ 2 := by
    rw [← mul_assoc, ray_quadratic, show r ^ 2 = _ from Real.sq_sqrt hD.le]
    change (A * s ^ 2 + B * s + C) * (4 * A) = _
    ring
  let a := (-r - B) / (2 * A)
  let b := (r - B) / (2 * A)
  have htwo : 0 < 2 * A := by positivity
  have hab : a < b := (div_lt_div_iff_of_pos_right htwo).mpr (by linarith only [hr])
  have hmul (s : ℝ) : 0 < (1 + s ^ 2) * (4 * A) := by positivity
  have hc (s : ℝ) : dist (ray s) p ≤ 1 ↔ s ∈ Set.Icc a b := by
    rw [← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1), one_pow, ← sub_nonpos,
      ← mul_le_mul_iff_left₀ (hmul s), zero_mul, hsq, sub_nonpos, sq_le_sq, abs_of_pos hr,
      abs_le, Set.mem_Icc, div_le_iff₀ htwo, le_div_iff₀ htwo, mul_comm s (2 * A),
      sub_le_iff_le_add, le_sub_iff_add_le]
  refine ⟨a, b, (peripheral_mem_span ((hc a).mpr ⟨le_rfl, hab.le⟩)).1, hab,
    (peripheral_mem_span ((hc b).mpr ⟨hab.le, le_rfl⟩)).2, hc, ?_⟩
  intro s
  rw [← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1), one_pow, ← sub_neg,
    ← mul_lt_mul_iff_left₀ (hmul s), zero_mul, hsq, sub_neg, sq_lt_sq, abs_of_pos hr,
    abs_lt, Set.mem_Ioo, div_lt_iff₀ htwo, lt_div_iff₀ htwo, mul_comm s (2 * A),
    sub_lt_iff_lt_add, lt_sub_iff_add_lt]

theorem peripheral_supports_disjoint {i j : Fin 5} (h : i ≠ j) :
    Disjoint {s : ℝ | dist (ray s) (peripheral i) ≤ 1}
      {s : ℝ | dist (ray s) (peripheral j) ≤ 1} := by
  refine Set.disjoint_left.mpr fun s hi hj => h (Option.some.inj ?_)
  exact directions_disjoint (norm_ray s).le hi hj

end Lumii.Facet
