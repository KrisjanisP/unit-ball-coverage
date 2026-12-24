import Lumii.Localize.Core

/-! A closed-ball test on three sites, with the longest edge listed last. -/

namespace Lumii.Localize
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem triple_nonacute (x y z : E) {r : ℝ} (hr : 0 ≤ r)
    (h : dist x y ^ 2 + dist x z ^ 2 ≤ dist y z ^ 2) :
    (∃ t : E, dist t x ≤ r ∧ dist t y ≤ r ∧ dist t z ≤ r) ↔ dist y z ^ 2 ≤ 4 * r ^ 2 := by
  have hdiam : dist y z ^ 2 ≤ 4 * r ^ 2 ↔ dist y z ≤ 2 * r := by
    rw [show 4 * r ^ 2 = (2 * r) ^ 2 by ring, sq_le_sq₀ dist_nonneg (by positivity)]
  rw [hdiam]
  constructor
  · rintro ⟨t, -, hy, hz⟩
    linarith [dist_triangle_left y z t]
  · intro hyz
    refine ⟨midpoint ℝ y z, ?_, ?_, ?_⟩
    · rw [dist_comm, ← sq_le_sq₀ dist_nonneg hr]
      have hm :=
        EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq x y z
      linarith only [hm, h, hdiam.mpr hyz]
    · rw [dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    · rw [dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith

-- The three unnormalized weights sum to the denominator. This also proves
-- that division is safe, without a separate affine independence hypothesis.
private theorem triple_weights {a b c : ℝ} (hac : a ≤ c) (hbc : b ≤ c) (hlt : c < a + b) :
    let h := a + b - c
    let d := 4 * a * b - h ^ 2
    0 < d ∧ ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ B + C ≤ 1 ∧
      2 * B * a + C * h = a ∧ B * h + 2 * C * b = b ∧
      B * a + C * b = 2 * (a * b * c / d) := by
  intro h d
  have hh : 0 < h := sub_pos.mpr hlt
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := ha.trans_le hac
  have hB : 0 < b * (2 * a - h) := mul_pos hb (by dsimp [h]; linarith)
  have hC : 0 < a * (2 * b - h) := mul_pos ha (by dsimp [h]; linarith)
  have hsum : b * (2 * a - h) + a * (2 * b - h) + h * c = d := by
    dsimp [d, h]
    ring
  have hd : 0 < d := hsum ▸ add_pos (add_pos hB hC) (mul_pos hh hc)
  refine ⟨hd, b * (2 * a - h) / d, a * (2 * b - h) / d,
    (div_pos hB hd).le, (div_pos hC hd).le, ?_, ?_, ?_, ?_⟩
  · rw [← add_div, div_le_one₀ hd]
    exact hsum ▸ le_add_of_nonneg_right (mul_pos hh hc).le
  · field_simp
    dsimp [d]
    ring
  · field_simp
    dsimp [d]
    ring
  · field_simp
    dsimp [h]
    ring

private theorem triple_weighted (u v w : E) (B C : ℝ) :
    let p := B • u + C • v
    (1 - (B + C)) * ‖w‖ ^ 2 + B * ‖w - u‖ ^ 2 + C * ‖w - v‖ ^ 2 =
      ‖w - p‖ ^ 2 + (B * ‖u‖ ^ 2 + C * ‖v‖ ^ 2) - ‖p‖ ^ 2 := by
  intro p
  rw [norm_sub_sq_real w u, norm_sub_sq_real w v, norm_sub_sq_real w p]
  dsimp [p]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

private theorem triple_acute (u v : E) {a b c : ℝ} (s : ℝ)
    (hu : ‖u‖ ^ 2 = a) (hv : ‖v‖ ^ 2 = b) (huv : ‖u - v‖ ^ 2 = c)
    (hac : a ≤ c) (hbc : b ≤ c) (hlt : c < a + b) :
    (∃ w : E, ‖w‖ ^ 2 ≤ s ∧ ‖w - u‖ ^ 2 ≤ s ∧ ‖w - v‖ ^ 2 ≤ s) ↔
      a * b * c ≤ s * (4 * a * b - (a + b - c) ^ 2) := by
  obtain ⟨hd, B, C, hB, hC, hBC, hBa, hCb, hR⟩ := triple_weights hac hbc hlt
  rw [← div_le_iff₀ hd]
  let R := a * b * c / (4 * a * b - (a + b - c) ^ 2)
  let p := B • u + C • v
  have hi : 2 * ⟪u, v⟫ = a + b - c := by
    rw [norm_sub_sq_real, hu, hv] at huv
    linarith only [huv]
  have hpu : 2 * ⟪p, u⟫ = a := by
    dsimp [p]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, real_inner_comm u v]
    linear_combination hBa + C * hi
  have hpv : 2 * ⟪p, v⟫ = b := by
    dsimp [p]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv]
    linear_combination hCb + B * hi
  have hp : ‖p‖ ^ 2 = R := by
    have hpp : ⟪p, B • u + C • v⟫ = ‖p‖ ^ 2 := real_inner_self_eq_norm_sq p
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hpp
    change B * a + C * b = 2 * R at hR
    linarith only [hpp, hR, congrArg (B * ·) hpu, congrArg (C * ·) hpv]
  constructor
  · rintro ⟨w, hw, hwu, hwv⟩
    have he := triple_weighted u v w B C
    dsimp only at he
    rw [hu, hv, hR, hp] at he
    calc
      R ≤ (1 - (B + C)) * ‖w‖ ^ 2 + B * ‖w - u‖ ^ 2 + C * ‖w - v‖ ^ 2 := by
        rw [he]
        change R ≤ ‖w - p‖ ^ 2 + 2 * R - R
        linarith only [sq_nonneg ‖w - p‖]
      _ ≤ (1 - (B + C)) * s + B * s + C * s :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hBC))
          (mul_le_mul_of_nonneg_left hwu hB)) (mul_le_mul_of_nonneg_left hwv hC)
      _ = s := by ring
  · intro h
    refine ⟨p, hp.trans_le h, ?_, ?_⟩
    · rw [norm_sub_sq_real, hpu, hu, sub_add_cancel, hp]
      exact h
    · rw [norm_sub_sq_real, hpv, hv, sub_add_cancel, hp]
      exact h

omit [InnerProductSpace ℝ E] in
private theorem triple_translate (x y z : E) {r : ℝ} (hr : 0 ≤ r) :
    (∃ t : E, dist t x ≤ r ∧ dist t y ≤ r ∧ dist t z ≤ r) ↔
      ∃ w : E, ‖w‖ ^ 2 ≤ r ^ 2 ∧ ‖w - (y - x)‖ ^ 2 ≤ r ^ 2 ∧ ‖w - (z - x)‖ ^ 2 ≤ r ^ 2 := by
  have hnorm (t q : E) : dist t q ≤ r ↔ ‖t - q‖ ^ 2 ≤ r ^ 2 := by
    rw [dist_eq_norm, sq_le_sq₀ (norm_nonneg _) hr]
  simp only [hnorm]
  constructor
  · rintro ⟨t, hx, hy, hz⟩
    exact ⟨t - x, hx, by rwa [sub_sub_sub_cancel_right], by rwa [sub_sub_sub_cancel_right]⟩
  · rintro ⟨w, hx, hy, hz⟩
    exact ⟨w + x, by rwa [add_sub_cancel_right], by rwa [← sub_sub_eq_add_sub],
      by rwa [← sub_sub_eq_add_sub]⟩

/-- Exact three-site feasibility, including repeated sites and boundary contact. -/
theorem triple_iff (x y z : E) {a b c r : ℝ}
    (ha : a = dist x y ^ 2) (hb : b = dist x z ^ 2) (hc : c = dist y z ^ 2)
    (hac : a ≤ c) (hbc : b ≤ c) (hr : 0 ≤ r) :
    (∃ t : E, dist t x ≤ r ∧ dist t y ≤ r ∧ dist t z ≤ r) ↔
      if a + b ≤ c then c ≤ 4 * r ^ 2 else
        a * b * c ≤ r ^ 2 * (4 * a * b - (a + b - c) ^ 2) := by
  split
  next h =>
    rw [hc]
    exact triple_nonacute x y z hr (by rwa [← ha, ← hb, ← hc])
  next h =>
    rw [triple_translate x y z hr]
    apply triple_acute (y - x) (z - x) (r ^ 2) _ _ _ hac hbc (lt_of_not_ge h)
    · rw [ha, dist_comm, dist_eq_norm]
    · rw [hb, dist_comm, dist_eq_norm]
    · rw [hc, sub_sub_sub_cancel_right, dist_eq_norm]

end Lumii.Localize
