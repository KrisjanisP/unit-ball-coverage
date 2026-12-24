import Mathlib.Analysis.Real.Sqrt

/-! Integer sign tests for a hit and for comparing two squared distances. -/

namespace Lumii.Localize.Nearest

private def sgn {R : Type} [Zero R] [LinearOrder R] (x : R) : ℤ :=
  if x < 0 then -1 else if x = 0 then 0 else 1

private def rootSign (b u : ℤ) : ℤ :=
  if u = 0 then 0 else sgn b

/-- Sign of `a + b√u` for nonnegative `u`. -/
def sign1 (a b u : ℤ) : ℤ :=
  let s := sgn a
  let t := rootSign b u
  if s * t < 0 then s * sgn (a^2 - b^2 * u)
  else if s = 0 then t else s

/-- Sign of `a + b√u + c√v` for nonnegative `u` and `v`. -/
def sign2 (a b u c v : ℤ) : ℤ :=
  let s := sign1 a b u
  let t := rootSign c v
  if s * t < 0 then s * sign1 (a^2 + b^2 * u - c^2 * v) (2 * a * b) u
  else if s = 0 then t else s

private theorem sgn_cast (a : ℤ) : sgn a = sgn (a : ℝ) := by simp [sgn]

private theorem sgn_neg {x : ℝ} (h : x < 0) : sgn x = -1 := by simp [sgn, h]

private theorem sgn_pos {x : ℝ} (h : 0 < x) : sgn x = 1 := by
  simp [sgn, h.not_gt, h.ne']

private theorem sgn_zero : sgn (0 : ℝ) = 0 := by simp [sgn]

private theorem sgn_mul (x y : ℝ) : sgn (x * y) = sgn x * sgn y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy <;> try simp [sgn_zero]
  · rw [sgn_neg hx, sgn_neg hy, sgn_pos (mul_pos_of_neg_of_neg hx hy)]; decide
  · rw [sgn_neg hx, sgn_pos hy, sgn_neg (mul_neg_of_neg_of_pos hx hy)]; decide
  · rw [sgn_pos hx, sgn_neg hy, sgn_neg (mul_neg_of_pos_of_neg hx hy)]; decide
  · rw [sgn_pos hx, sgn_pos hy, sgn_pos (mul_pos hx hy)]; decide

private theorem rootSign_spec (b u : ℤ) (hu : 0 ≤ u) :
    rootSign b u = sgn ((b : ℝ) * Real.sqrt u) := by
  rcases hu.eq_or_lt with h | h
  · subst u
    simp [rootSign, sgn_zero]
  · simp [rootSign, h.ne', sgn_cast, sgn_mul,
      sgn_pos (Real.sqrt_pos_of_pos (show (0 : ℝ) < u by exact_mod_cast h))]

-- For strictly opposite signs, x - y has the same nonzero sign as x.
-- Thus (x + y)(x - y) determines the sign of the sum, including cancellation.
private theorem sum_spec {x y : ℝ} {s t d : ℤ}
    (hs : s = sgn x) (ht : t = sgn y) (hd : d = sgn (x^2 - y^2)) :
    (if s * t < 0 then s * d else if s = 0 then t else s) = sgn (x + y) := by
  subst s t d
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [sgn_neg hx, sgn_neg hy, sgn_neg (add_neg hx hy)]
    simp
  · simp [sgn_neg hx, sgn_zero]
  · rw [sgn_neg hx, sgn_pos hy, sq_sub_sq, sgn_mul, sgn_neg (sub_neg.mpr (hx.trans hy))]
    simp
  · simp [sgn_zero]
  · simp [sgn_zero]
  · simp [sgn_zero]
  · rw [sgn_pos hx, sgn_neg hy, sq_sub_sq, sgn_mul, sgn_pos (sub_pos.mpr (hy.trans hx))]
    simp
  · simp [sgn_pos hx, sgn_zero]
  · rw [sgn_pos hx, sgn_pos hy, sgn_pos (add_pos hx hy)]
    simp

theorem sign1_spec (a b u : ℤ) (hu : 0 ≤ u) :
    sign1 a b u =
      if (a : ℝ) + b * Real.sqrt u < 0 then -1
      else if (a : ℝ) + b * Real.sqrt u = 0 then 0 else 1 := by
  refine sum_spec (sgn_cast a) (rootSign_spec b u hu) ?_
  rw [sgn_cast, mul_pow, Real.sq_sqrt (by exact_mod_cast hu)]
  push_cast
  rfl

theorem sign2_spec (a b u c v : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    sign2 a b u c v =
      if (a : ℝ) + b * Real.sqrt u + c * Real.sqrt v < 0 then -1
      else if (a : ℝ) + b * Real.sqrt u + c * Real.sqrt v = 0 then 0 else 1 := by
  refine sum_spec (x := (a : ℝ) + b * Real.sqrt u)
    (sign1_spec a b u hu) (rootSign_spec c v hv) ?_
  rw [sign1_spec _ _ _ hu]
  have h : (a : ℝ) ^ 2 + b ^ 2 * u - c ^ 2 * v + 2 * a * b * Real.sqrt u =
      ((a : ℝ) + b * Real.sqrt u)^2 - (c * Real.sqrt v)^2 := by
    rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (by exact_mod_cast hu),
      Real.sq_sqrt (by exact_mod_cast hv)]
    ring
  push_cast
  rw [h]
  rfl

theorem sign2_cancel_equal : sign2 0 3 2 (-3) 2 = 0 := by decide

theorem sign2_cancel_distinct : sign2 0 (-2) 2 1 8 = 0 := by decide

theorem radical_zero : sign1 6 (-2) 9 = 0 ∧ sign2 0 7 0 (-4) 0 = 0 := by decide

theorem radical_negative : sign1 1 (-1) 2 = -1 ∧ sign2 1 1 2 (-1) 6 = -1 := by decide

end Lumii.Localize.Nearest
