import Lumii.PlaneCut.Reduce.Scale

/-! A two-sided exponential majorant for the exact failure recurrence. -/

namespace Lumii.PlaneCut.Reduce
noncomputable section

private theorem bad_exp_bound (l : ℕ) (a b : ℝ)
    (hbase : ∀ d : ℝ, fail l d ≤ (Real.exp (a*d) + Real.exp (-a*d)) * Real.exp (-a*b)) :
    ∀ (m : ℕ) (d : ℝ), bad l m d ≤
      (Real.exp (a*d) + Real.exp (-a*d)) * Real.exp ((m : ℝ)*(a^2/2)-a*b) := by
  intro m
  induction m with
  | zero =>
    intro d
    simpa [bad] using hbase d
  | succ m ih =>
    intro d
    have h1 := ih (d+1)
    have h2 := ih (d-1)
    have hc := Real.cosh_le_exp_half_sq a
    rw [Real.cosh_eq] at hc
    have ep : 0 ≤ Real.exp ((m : ℝ)*(a^2/2)-a*b) := le_of_lt (Real.exp_pos _)
    have ed : 0 ≤ Real.exp (a*d) + Real.exp (-a*d) := by positivity
    have hh := mul_le_mul_of_nonneg_left hc (mul_nonneg ed ep)
    have he1 : Real.exp (a*(d+1)) = Real.exp (a*d)*Real.exp a := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-a*(d+1)) = Real.exp (-a*d)*Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (a*(d-1)) = Real.exp (a*d)*Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; ring
    have he4 : Real.exp (-a*(d-1)) = Real.exp (-a*d)*Real.exp a := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he1, he2] at h1
    rw [he3, he4] at h2
    have he5 : Real.exp (((m+1 : ℕ) : ℝ)*(a^2/2)-a*b) =
        Real.exp ((m : ℝ)*(a^2/2)-a*b)*Real.exp (a^2/2) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [bad, he5]
    nlinarith

theorem bad_zero_le {l m : ℕ} (hl : 0 < l) (hm : 2*m ≤ l) :
    bad l m 0 ≤ 2 * Real.exp (-Real.sqrt l) := by
  let r : ℝ := Real.sqrt (Real.sqrt l)
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  have hs : 0 < Real.sqrt (l : ℝ) := Real.sqrt_pos.2 hlr
  have hr : 0 < r := Real.sqrt_pos.2 hs
  have hr2 : r^2 = Real.sqrt (l : ℝ) := Real.sq_sqrt (le_of_lt hs)
  have hr4 : r^4 = (l : ℝ) := fourth_root l
  let a : ℝ := 2/r
  let b : ℝ := r^3
  have ha : 0 < a := by dsimp [a]; positivity
  have hbase : ∀ d : ℝ, fail l d ≤ (Real.exp (a*d) + Real.exp (-a*d)) * Real.exp (-a*b) := by
    intro d
    unfold fail
    split_ifs with h
    · have hpow : b^4 < |d|^4 := by
        dsimp [b]
        rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ d^4)]
        calc
          (r^3)^4 = (r^4)^3 := by ring
          _ = (l : ℝ)^3 := by rw [hr4]
          _ < d^4 := h
      have hd : b < |d| := lt_of_not_ge fun hx =>
        hpow.not_ge (pow_le_pow_left₀ (abs_nonneg d) hx 4)
      have hsum : Real.exp (a * |d|) ≤ Real.exp (a*d) + Real.exp (-a*d) := by
        rcases le_total 0 d with h | h
        · rw [abs_of_nonneg h]
          exact le_add_of_nonneg_right (by positivity)
        · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
          exact le_add_of_nonneg_left (by positivity)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le)
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    · positivity
  have hbound := bad_exp_bound l a b hbase m 0
  simp only [mul_zero, Real.exp_zero] at hbound
  norm_num at hbound
  have hm' : (2 : ℝ)*m ≤ l := by exact_mod_cast hm
  have hexp : (m : ℝ)*(a^2/2)-a*b ≤ -Real.sqrt (l : ℝ) := by
    dsimp [a, b]
    have hr2pos : 0 < r^2 := sq_pos_of_pos hr
    have hh : (2 * (m : ℝ)) / r^2 ≤ r^2 := by
      apply (div_le_iff₀ hr2pos).2
      nlinarith [hr4]
    have heq : (m : ℝ) * ((2/r)^2/2) - (2/r)*r^3 =
        (2*(m : ℝ))/r^2 - 2*r^2 := by
      field_simp
    rw [heq]
    nlinarith

  exact hbound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num))

end
end Lumii.PlaneCut.Reduce
