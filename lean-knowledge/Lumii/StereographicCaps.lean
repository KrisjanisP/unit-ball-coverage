import Mathlib

/-! Stereographic coordinates on the unit sphere and their cap inequalities. -/

namespace Lumii.SphereChart

open scoped InnerProductSpace
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The omitted point of the stereographic chart. -/
def north : Space := WithLp.toLp 2 ![0, 0, 1]

/-- Inverse stereographic projection onto the unit sphere with `north` removed. -/
def lift (x : Plane) : Space :=
  WithLp.toLp 2 ![
    2 * x 0 / (1 + (x 0 ^ 2 + x 1 ^ 2)),
    2 * x 1 / (1 + (x 0 ^ 2 + x 1 ^ 2)),
    (x 0 ^ 2 + x 1 ^ 2 - 1) / (1 + (x 0 ^ 2 + x 1 ^ 2))]

/-- Stereographic projection, with real division also defining it at the pole. -/
def project (u : Space) : Plane :=
  WithLp.toLp 2 ![u 0 / (1 - u 2), u 1 / (1 - u 2)]

/-- Circle centre for a cap whose boundary does not contain the pole. -/
def circleCenter (a : Space) (b : ℝ) : Plane :=
  WithLp.toLp 2 ![-a 0 / (a 2 - b), -a 1 / (a 2 - b)]

/-- Squared circle radius, defined by the usual real division in all cases. -/
def radiusSq (a : Space) (b : ℝ) : ℝ :=
  (‖a‖ ^ 2 - b ^ 2) / (a 2 - b) ^ 2

/-- The closed disk or its closed exterior according to the pole's side. -/
def side (a : Space) (b : ℝ) (x : Plane) : Prop :=
  if a 2 < b then ‖x - circleCenter a b‖ ^ 2 ≤ radiusSq a b
  else radiusSq a b ≤ ‖x - circleCenter a b‖ ^ 2

lemma norm_sq_plane (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma norm_sq_space (x : Space) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

lemma inner_space (x y : Space) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three, RCLike.inner_apply, mul_comm]

theorem norm_north : ‖north‖ = 1 := by
  have h := norm_sq_space north
  simp only [north, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  norm_num at h
  change ‖north‖ = 1 ∨ ‖north‖ = -1 at h
  rcases h with h | h <;> nlinarith [norm_nonneg north]

theorem inner_north (a : Space) : ⟪a, north⟫_ℝ = a 2 := by
  simp [inner_space, north]

theorem norm_lift (x : Plane) : ‖lift x‖ = 1 := by
  have hd : 0 < 1 + (x 0 ^ 2 + x 1 ^ 2) := by positivity
  have h := norm_sq_space (lift x)
  have he : (lift x) 0 ^ 2 + (lift x) 1 ^ 2 + (lift x) 2 ^ 2 = 1 := by
    simp [lift]
    field_simp
    ring
  rw [he] at h
  nlinarith [norm_nonneg (lift x)]

theorem lift_ne_north (x : Plane) : lift x ≠ north := by
  intro h
  have he := congrArg (fun u : Space => u 2) h
  simp [lift, north] at he
  have hd : 0 < 1 + (x 0 ^ 2 + x 1 ^ 2) := by positivity
  field_simp at he
  linarith

theorem project_lift (x : Plane) : project (lift x) = x := by
  have hd : 0 < 1 + (x 0 ^ 2 + x 1 ^ 2) := by positivity
  ext i
  fin_cases i <;> simp [project, lift] <;> field_simp <;> ring

theorem lift_project {u : Space} (hu : ‖u‖ = 1) (hne : u ≠ north) :
    lift (project u) = u := by
  have hs := norm_sq_space u
  rw [hu] at hs
  have h2 : u 2 ≠ 1 := by
    intro h
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    apply hne
    ext i
    fin_cases i <;> simp [north, h0, h1, h]
  have hd : 1 - u 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
  have hden : 1 + ((u 0 / (1 - u 2)) ^ 2 + (u 1 / (1 - u 2)) ^ 2) ≠ 0 := by
    positivity
  have hs0 := congrArg (fun z : ℝ => u 0 * z) hs
  have hs1 := congrArg (fun z : ℝ => u 1 * z) hs
  ext i
  fin_cases i <;> simp [lift, project] <;> field_simp <;> nlinarith [hs, hs0, hs1]

/-- Numerator of the cap residual in stereographic coordinates. -/
def quadratic (a : Space) (b : ℝ) (x : Plane) : ℝ :=
  (a 2 - b) * (x 0 ^ 2 + x 1 ^ 2) + 2 * a 0 * x 0 +
    2 * a 1 * x 1 - (a 2 + b)

/-- Clearing the positive stereographic denominator gives the cap polynomial. -/
theorem cap_residual_mul (a : Space) (b : ℝ) (x : Plane) :
    (⟪a, lift x⟫_ℝ - b) * (1 + x 0 ^ 2 + x 1 ^ 2) = quadratic a b x := by
  have hd : 1 + (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := by positivity
  rw [inner_space]
  simp [lift, quadratic]
  field_simp
  ring

/-- A cap becomes a quadratic inequality, including the zero-leading case. -/
theorem cap_lift_iff_quadratic (a : Space) (b : ℝ) (x : Plane) :
    b ≤ ⟪a, lift x⟫_ℝ ↔
      0 ≤ (a 2 - b) * (x 0 ^ 2 + x 1 ^ 2) + 2 * a 0 * x 0 +
        2 * a 1 * x 1 - (a 2 + b) := by
  have hd : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 := by positivity
  have h := cap_residual_mul a b x
  unfold quadratic at h
  rw [← h, mul_nonneg_iff_of_pos_right hd, sub_nonneg]

/-- With zero quadratic coefficient the remaining inequality is linear.
For a regular cap, `transverse_ne_zero` makes this a genuine half-plane. -/
theorem cap_lift_iff_halfplane (a : Space) (b : ℝ) (h : a 2 = b) (x : Plane) :
    b ≤ ⟪a, lift x⟫_ℝ ↔ b ≤ a 0 * x 0 + a 1 * x 1 := by
  rw [cap_lift_iff_quadratic, h]
  constructor <;> intro hh <;> nlinarith

/-- A regular cap through the pole has nonzero transverse normal. -/
theorem transverse_ne_zero (a : Space) (b : ℝ) (h : a 2 = b)
    (hreg : |b| < ‖a‖) : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
  by_contra hc
  push Not at hc
  have hn := norm_sq_space a
  rw [hc.1, hc.2, h] at hn
  have hab : 0 ≤ |b| := abs_nonneg _
  have hnorm : 0 ≤ ‖a‖ := norm_nonneg _
  nlinarith [sq_abs b]

/-- Completing the square retains the sign of the leading coefficient. -/
theorem quadratic_factor (a : Space) (b : ℝ) (hk : a 2 ≠ b) (x : Plane) :
    (a 2 - b) * (‖x - circleCenter a b‖ ^ 2 - radiusSq a b) = quadratic a b x := by
  have hk' : a 2 - b ≠ 0 := sub_ne_zero.mpr hk
  rw [norm_sq_plane]
  simp [circleCenter, radiusSq, quadratic, PiLp.sub_apply, norm_sq_space]
  field_simp
  ring

theorem cap_lift_iff_side (a : Space) (b : ℝ) (hk : a 2 ≠ b) (x : Plane) :
    b ≤ ⟪a, lift x⟫_ℝ ↔ side a b x := by
  rw [cap_lift_iff_quadratic]
  change 0 ≤ quadratic a b x ↔ _
  rw [← quadratic_factor a b hk x]
  unfold side
  split_ifs with h
  · have hn : a 2 - b < 0 := by linarith
    constructor <;> intro hh <;> nlinarith
  · have hp : 0 < a 2 - b := by
      rcases lt_or_gt_of_ne hk with hh | hh <;> linarith
    constructor <;> intro hh <;> nlinarith

theorem radiusSq_pos (a : Space) (b : ℝ) (h : |b| < ‖a‖) (hk : a 2 ≠ b) :
    0 < radiusSq a b := by
  unfold radiusSq
  have hn : 0 ≤ ‖a‖ := norm_nonneg _
  have hab : 0 ≤ |b| := abs_nonneg _
  have hs : b ^ 2 < ‖a‖ ^ 2 := by nlinarith [sq_abs b]
  exact div_pos (sub_pos.mpr hs) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))

end
end Lumii.SphereChart
