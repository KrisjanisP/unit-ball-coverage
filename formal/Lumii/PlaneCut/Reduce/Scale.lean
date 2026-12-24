import Lumii.PlaneCut.Reduce.Bias

/-!
Use the term of degree `2*h+2` in the exponential series to obtain an
integer cutoff. This version works for every larger length. The square
roots and exponential appear in the error analysis, not the choices.
-/

namespace Lumii.PlaneCut.Reduce
noncomputable section

def cutoff (A h : ℕ) := 2 * A * 2^h * (2*h+2).factorial + 1

def err (n : ℕ) : ℝ := 1 / Real.sqrt (Real.sqrt n)

theorem cutoff_pos (A h : ℕ) : 0 < cutoff A h := Nat.succ_pos _

theorem cutoff_bound {A h n : ℕ} (hn : cutoff A h ≤ n) :
    (A : ℝ) * (1 + (n : ℝ))^h * (2 * Real.exp (-Real.sqrt n)) < 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (cutoff_pos A h).trans_le hn
  have hn0 : (0 : ℝ) < n := by linarith
  have big : 2 * (A : ℝ) * 2^h * (2*h+2).factorial < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_succ_le hn)
  have hf : 0 < ((2*h+2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), one_mul]
  refine lt_of_lt_of_le ?_ (Real.pow_div_factorial_le_exp _ (Real.sqrt_nonneg _) (2*h+2))
  rw [lt_div_iff₀ hf, pow_add, pow_mul, Real.sq_sqrt hn0.le]
  calc
    _ ≤ (A : ℝ) * (2 * (n : ℝ))^h * 2 * (2*h+2).factorial := by gcongr; linarith
    _ = (n : ℝ)^h * (2 * A * 2^h * (2*h+2).factorial) := by ring
    _ < _ := mul_lt_mul_of_pos_left big (pow_pos hn0 _)

theorem fourth_root (n : ℕ) : (Real.sqrt (Real.sqrt n))^4 = n := by
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

theorem err_nonneg (n : ℕ) : 0 ≤ err n := by unfold err; positivity

theorem err_anti {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : err n ≤ err m := by
  unfold err
  gcongr

theorem err_of_pow {m n : ℕ} (hm : 0 < m) (hmn : m^4 ≤ n) :
    err n ≤ 1 / (m : ℝ) := by
  apply one_div_le_one_div_of_le (by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [fourth_root]
  exact_mod_cast hmn

theorem err_double (n : ℕ) (hn : 0 < n) : 8 * err (2*n) ≤ 7 * err n := by
  unfold err
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [mul_one, mul_one, mul_pow, mul_pow, fourth_root, fourth_root, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith [(Nat.cast_pos (α := ℝ)).mpr hn]

theorem err_of_discrepancy {n : ℕ} (hn : 0 < n) {d : ℝ} (hd : d^4 ≤ (n : ℝ)^3) :
    |d / (n : ℝ)| ≤ err n := by
  have hp : (0 : ℝ) < n := by positivity
  rw [abs_div, abs_of_pos hp, err, div_le_div_iff₀ hp (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [mul_pow, fourth_root, one_mul, Even.pow_abs (by decide : Even 4)]
  exact (mul_le_mul_of_nonneg_right hd hp.le).trans_eq (by ring)

end
end Lumii.PlaneCut.Reduce
