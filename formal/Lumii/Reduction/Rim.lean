import Lumii.CapFrame
import Lumii.CapClassification
import Mathlib

/-! An explicit parametrization of a hyperplane section, including tangencies. -/
namespace Lumii.Reduction
open scoped InnerProductSpace
open SphereDepth
noncomputable section

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

def axis {d : ℕ} : Vec (d + 1) := EuclideanSpace.single 0 1

theorem axis_unit {d : ℕ} : ‖@axis d‖ = 1 := by simp [axis]

variable {d : ℕ}

private def prepend (t : ℝ) (v : Vec d) : Vec (d + 1) :=
  WithLp.toLp 2 (Fin.cons t v.ofLp)

private def tail (x : Vec (d + 1)) : Vec d :=
  WithLp.toLp 2 (Fin.tail x.ofLp)

private lemma prepend_zero (t : ℝ) (v : Vec d) : prepend t v 0 = t := by
  simp [prepend]

private lemma tail_prepend (t : ℝ) (v : Vec d) : tail (prepend t v) = v := by
  simp [tail, prepend]

private lemma prepend_tail (x : Vec (d + 1)) : prepend (x 0) (tail x) = x := by
  simp [prepend, tail, Fin.cons_self_tail]

private lemma norm_split (x : Vec (d + 1)) : ‖x‖ ^ 2 = x 0 ^ 2 + ‖tail x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
  rfl

private lemma inner_split (x y : Vec (d + 1)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + ⟪tail x, tail y⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ, Real.inner_apply, PiLp.inner_apply]
  rfl

private def frame (a : Vec (d + 1)) : Vec (d + 1) ≃ₗᵢ[ℝ] Vec (d + 1) :=
  (ℝ ∙ (axis - tip a))ᗮ.reflection

private lemma inner_frame (a x y : Vec (d + 1)) :
    ⟪x, frame a y⟫_ℝ = ⟪(frame a).symm x, y⟫_ℝ :=
  ((frame a).symm.inner_map_eq_flip x y).symm

private lemma frame_first {a : Vec (d + 1)} (ha : a ≠ 0) (x : Vec (d + 1)) :
    (frame a).symm x 0 = ⟪x, tip a⟫_ℝ := by
  have h : frame a axis = tip a :=
    Submodule.reflection_sub (axis_unit.trans (norm_tip ha).symm)
  rw [← h, inner_frame]
  simp [axis, EuclideanSpace.inner_single_right]

private lemma frame_first_eq {a : Vec (d + 1)} (ha : a ≠ 0) (x : Vec (d + 1)) (b : ℝ) :
    (frame a).symm x 0 = b / ‖a‖ ↔ ⟪a, x⟫_ℝ = b := by
  rw [frame_first ha, tip, real_inner_smul_right, real_inner_comm, ← div_eq_inv_mul,
    div_left_inj' (norm_ne_zero_iff.mpr ha)]

private def scale (a : Vec (d + 1)) (b : ℝ) : ℝ :=
  Real.sqrt (1 - (b / ‖a‖) ^ 2)

private lemma scale_sq {a : Vec (d + 1)} {b : ℝ} (ha : a ≠ 0) (hb : |b| ≤ ‖a‖) :
    scale a b ^ 2 = 1 - (b / ‖a‖) ^ 2 := by
  have ht : |b / ‖a‖| ≤ |(1 : ℝ)| := by
    rw [abs_div, abs_of_nonneg (norm_nonneg _), abs_one, div_le_one (norm_pos_iff.mpr ha)]
    exact hb
  exact Real.sq_sqrt (sub_nonneg.mpr (by simpa using sq_le_sq.mpr ht))

/-- Reflect the latitude with first coordinate `b / ‖a‖` to the required rim. -/
def rim (a : Vec (d + 1)) (b : ℝ) (z : Vec d) : Vec (d + 1) :=
  frame a (prepend (b / ‖a‖) (scale a b • z))

def down (a : Vec (d + 1)) (b : ℝ) (c : Vec (d + 1)) : Vec d :=
  scale a b • tail ((frame a).symm c)

def shiftBound (a : Vec (d + 1)) (b : ℝ) (c : Vec (d + 1)) (β : ℝ) : ℝ :=
  β - b / ‖a‖ * ⟪c, tip a⟫_ℝ

private lemma rim_spec {a : Vec (d + 1)} {b : ℝ} (ha : a ≠ 0) (hb : |b| ≤ ‖a‖)
    {z : Vec d} (hz : ‖z‖ = 1) : ‖rim a b z‖ = 1 ∧ ⟪a, rim a b z⟫_ℝ = b := by
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [rim, (frame a).norm_map, norm_split, prepend_zero, tail_prepend, norm_smul, hz,
      mul_one, Real.norm_eq_abs, sq_abs, scale_sq ha hb]
    ring
  · rw [← frame_first_eq ha, rim, (frame a).symm_apply_apply, prepend_zero]

theorem rim_unit {a : Vec (d + 1)} {b : ℝ} (ha : a ≠ 0) (hb : |b| ≤ ‖a‖)
    {z : Vec d} (hz : ‖z‖ = 1) : ‖rim a b z‖ = 1 :=
  (rim_spec ha hb hz).1

theorem rim_eq {a : Vec (d + 1)} {b : ℝ} (ha : a ≠ 0) (hb : |b| ≤ ‖a‖)
    {z : Vec d} (hz : ‖z‖ = 1) : ⟪a, rim a b z⟫_ℝ = b :=
  (rim_spec ha hb hz).2

private lemma unit_direction (hd : 1 ≤ d) (v : Vec d) : ∃ z : Vec d, ‖z‖ = 1 ∧ ‖v‖ • z = v := by
  by_cases hv : v = 0
  · exact ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp, by simp [hv]⟩
  · exact ⟨tip v, norm_tip hv, smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v⟩

theorem rim_onto (hd : 1 ≤ d) {a : Vec (d + 1)} {b : ℝ} (ha : a ≠ 0) (hb : |b| ≤ ‖a‖)
    {x : Vec (d + 1)} (hx : ‖x‖ = 1) (he : ⟪a, x⟫_ℝ = b) :
    ∃ z : Vec d, ‖z‖ = 1 ∧ rim a b z = x := by
  have h₀ := (frame_first_eq ha x b).mpr he
  have hs : scale a b = ‖tail ((frame a).symm x)‖ := by
    have hscale : 0 ≤ scale a b := Real.sqrt_nonneg _
    apply (sq_eq_sq₀ hscale (norm_nonneg _)).mp
    rw [scale_sq ha hb]
    have h := norm_split ((frame a).symm x)
    rw [(frame a).symm.norm_map, hx, h₀] at h
    linarith
  obtain ⟨z, hz, hv⟩ := unit_direction hd (tail ((frame a).symm x))
  refine ⟨z, hz, ?_⟩
  rw [rim, hs, hv, ← h₀, prepend_tail, (frame a).apply_symm_apply]

theorem rim_test (a : Vec (d + 1)) (b : ℝ) (c : Vec (d + 1)) (β : ℝ) (z : Vec d) :
    β ≤ ⟪c, rim a b z⟫_ℝ ↔ shiftBound a b c β ≤ ⟪down a b c, z⟫_ℝ := by
  have h : (frame a).symm c 0 * (b / ‖a‖) = b / ‖a‖ * ⟪c, tip a⟫_ℝ := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [frame_first ha, mul_comm]
  rw [rim, inner_frame, inner_split, prepend_zero, tail_prepend,
    h, real_inner_smul_right, shiftBound, down, real_inner_smul_left, sub_le_iff_le_add']

end
end Lumii.Reduction
