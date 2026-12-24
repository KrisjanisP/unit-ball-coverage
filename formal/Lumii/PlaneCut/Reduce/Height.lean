import Lumii.PlaneCut.Reduce.Capacity

/-! The largest request has length at most a fixed multiple of the fourth log power. -/

namespace Lumii.PlaneCut.Reduce
noncomputable section

theorem height_le (k : ℕ) (hk : 0 < k) :
    (Nat.clog 2 k : ℝ) + 1 ≤ 2 * (1 + Real.log ((k : ℝ) + 1)) := by
  have hl : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  by_cases h : k = 1
  · subst k
    norm_num [Nat.clog] at *
    linarith
  · have hk' : 1 < k := by omega
    have hc := Nat.clog_pos (by decide : 1 < 2) hk'
    have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hk'
    have hp' : 2 ^ (Nat.clog 2 k - 1) < k := by simpa [Nat.pred_eq_sub_one] using hp
    have hpR : (2 : ℝ) ^ (Nat.clog 2 k - 1) ≤ (k : ℝ) + 1 := by
      exact_mod_cast (show 2 ^ (Nat.clog 2 k - 1) ≤ k + 1 by omega)
    have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ (Nat.clog 2 k - 1)) hpR
    rw [Real.log_pow] at hlog
    have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have he : ((Nat.clog 2 k - 1 : ℕ) : ℝ) + 1 = (Nat.clog 2 k : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hc)
    have hn : (0 : ℝ) ≤ ((Nat.clog 2 k - 1 : ℕ) : ℝ) := by positivity
    nlinarith

def Catalogue.width {K : Type} (C : Catalogue K) (ρ : ℕ) : ℝ :=
  1 + 512 * ((2 ^ C.rootExp ρ : ℕ) : ℝ)

theorem Catalogue.width_le {K : Type} (C : Catalogue K) (ρ k : ℕ)
    (hr : 0 < ρ) (hk : 0 < k) :
    1 + 2 * ((2 ^ C.mergeExp ρ (Nat.clog 2 k) : ℕ) : ℝ) ≤
      C.width ρ * (1 + Real.log ((k : ℝ) + 1))^4 := by
  have hcap := (C.capacity_spec ρ (Nat.clog 2 k) hr).2.2.2.1
  have hcapR : ((2 ^ C.mergeExp ρ (Nat.clog 2 k) : ℕ) : ℝ) ≤
      ((2 ^ C.rootExp ρ : ℕ) : ℝ) * (2 * ((Nat.clog 2 k : ℝ) + 1))^4 := by
    exact_mod_cast hcap
  have hh := height_le k hk
  have hl : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have hL : 1 ≤ 1 + Real.log ((k : ℝ) + 1) := by linarith
  have hp : (2 * ((Nat.clog 2 k : ℝ) + 1))^4 ≤
      (4 * (1 + Real.log ((k : ℝ) + 1)))^4 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hp1 : 1 ≤ (1 + Real.log ((k : ℝ) + 1))^4 := one_le_pow₀ hL
  have hroot : 0 ≤ ((2 ^ C.rootExp ρ : ℕ) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hp hroot
  dsimp [Catalogue.width]
  nlinarith

end
end Lumii.PlaneCut.Reduce
