import Lumii.PlaneCut.Trace.Patterns

/-! A strict sign comparison for a radical, including zero summands. -/

namespace Lumii.PlaneCut.Trace

theorem root_pos_iff (a b w : ℝ) (hw : 0 ≤ w) :
    0 < a + b * Real.sqrt w ↔
      (0 < a ∧ (¬ b < 0 ∨ b*b*w < a*a)) ∨
        (0 < b ∧ a*a < b*b*w) := by
  have hs : 0 ≤ Real.sqrt w := Real.sqrt_nonneg w
  have hs2 : (Real.sqrt w)^2 = w := Real.sq_sqrt hw
  set x := b * Real.sqrt w with hx
  have hx2 : x^2 = b*b*w := by rw [hx]; nlinarith [hs2]
  by_cases ha : 0 < a
  · by_cases hb : b < 0
    · have hxn : x ≤ 0 := by rw [hx]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hb) hs
      simp only [ha, hb, not_true_eq_false, false_or, true_and, false_and, or_false,
        show ¬ 0 < b by linarith]
      constructor <;> intro h <;> nlinarith [sq_nonneg (a + x), sq_nonneg (a - x)]
    · have hxp : 0 ≤ x := by rw [hx]; exact mul_nonneg (le_of_not_gt hb) hs
      simp [ha, hb]
      linarith
  · by_cases hb : 0 < b
    · have hxp : 0 ≤ x := by rw [hx]; exact mul_nonneg (le_of_lt hb) hs
      simp only [ha, false_and, false_or, hb, true_and]
      constructor <;> intro h <;> nlinarith [sq_nonneg (a + x), sq_nonneg (a - x)]
    · have hxn : x ≤ 0 := by rw [hx]; exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hb) hs
      simp only [ha, hb, false_and, or_false]
      constructor
      · intro h; linarith
      · intro h; exact False.elim h

end Lumii.PlaneCut.Trace
