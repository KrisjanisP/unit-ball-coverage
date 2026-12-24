import Lumii.PlaneCut.Potential

/-! A finite dyadic budget for the sum of missed heavy trace probabilities. -/

namespace Lumii.PlaneCut.Sample

noncomputable section
open scoped Classical

private theorem half_power (N : ℕ) (hN : 1 ≤ N) :
    (1 - 1 / (N : ℝ)) ^ N ≤ 1 / 2 := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by positivity
  have hx0 : (0 : ℝ) ≤ 1 / N := by positivity
  have hx1 : (1 : ℝ) / N ≤ 1 := by
    rw [div_le_one hNp]
    exact hNr
  have hb : (2 : ℝ) ≤ (1 + 1 / (N : ℝ)) ^ N := by
    have h := one_add_mul_le_pow (a := 1 / (N : ℝ)) (by linarith) N
    have : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp
    linarith
  have hp : (1 - 1 / (N : ℝ)) ^ N * (1 + 1 / (N : ℝ)) ^ N ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀
    · positivity
    · nlinarith [sq_nonneg (1 / (N : ℝ))]
  have hnon : 0 ≤ (1 - 1 / (N : ℝ)) ^ N := by positivity
  nlinarith

theorem miss_bound {K : Type*} (pool : Finset K) (w : K → ℝ)
    (heavy : Finset (Set K)) (ρ j : ℕ)
    (hw0 : ∀ k ∈ pool, 0 ≤ w k) (hw : ∑ k ∈ pool, w k = 1)
    (hρ : 2 ≤ ρ) (hcard : 4 * heavy.card < 2 ^ j)
    (hheavy : ∀ U ∈ heavy, 1 / (4 * (ρ : ℝ)) < mass pool w U) :
    ∑ U ∈ heavy, (1 - mass pool w U) ^ (4 * ρ * j) ≤ (1 : ℝ) / 4 := by
  classical
  have hN : 1 ≤ 4 * ρ := by omega
  have hhalf := half_power (4 * ρ) hN
  have hone (U : Set K) : mass pool w U ≤ 1 := by
    rw [← hw]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k hk _ => hw0 k hk)
  have hterm (U : Set K) (hU : U ∈ heavy) :
      (1 - mass pool w U) ^ (4 * ρ * j) ≤ (1 / 2 : ℝ) ^ j := by
    have hn : 0 ≤ 1 - mass pool w U := by linarith [hone U]
    have hc : 1 - mass pool w U ≤ 1 - 1 / ((4 * ρ : ℕ) : ℝ) := by
      push_cast
      linarith [hheavy U hU]
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hn _) ((pow_le_pow_left₀ hn hc _).trans hhalf) _
  have hc : (4 : ℝ) * heavy.card < 2 ^ j := by exact_mod_cast hcard
  have hpow : (0 : ℝ) < 2 ^ j := by positivity
  calc
    _ ≤ ∑ _U ∈ heavy, (1 / 2 : ℝ) ^ j := Finset.sum_le_sum hterm
    _ = (heavy.card : ℝ) / (2 : ℝ) ^ j := by simp [div_eq_mul_inv]
    _ ≤ 1 / 4 := by
      apply (div_le_iff₀ hpow).2
      linarith

theorem draw_parameters (heavy : Finset (Set K)) (ρ q : ℕ)
    (hρ : 2 ≤ ρ) (hq : heavy.card ≤ q) :
    0 < 4 * ρ * (Nat.log 2 (4 * q) + 1) ∧
      4 * heavy.card < 2 ^ (Nat.log 2 (4 * q) + 1) := by
  constructor
  · positivity
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 hq)
      (Nat.lt_pow_succ_log_self (by decide) (4 * q))

end
end Lumii.PlaneCut.Sample
