import Mathlib

/-! Integer scales, the slab gap and the Newton iteration count. -/

namespace Lumii.Lens

def minor (D U : ℕ) := D.factorial * U ^ D

def base (D U : ℕ) := 32 * (D + 1) * minor D U

def reachScale (D U : ℕ) := (base D U) ^ ((D + 1) ^ 2)

def steps (D : ℕ) := Nat.clog 2 (8 * (D + 1) ^ 2)

private theorem steps_arg_gt_one (D : ℕ) : 1 < 8 * (D + 1) ^ 2 := by
  have : 0 < (D + 1) ^ 2 := by positivity
  omega

theorem scale_bounds {D U : ℕ} (hd : 2 ≤ D) (hU : 2 ≤ U) :
    let K := minor D U
    let τ := base D U
    let B := reachScale D U
    let α : ℝ := 2 * (τ : ℝ) ^ D
    (32 * (D + 1) * U ≤ τ) ∧ K < τ ∧ 2 ≤ τ ∧ 2 ≤ B ∧ (D * K + 1 ≤ B) ∧
      (1 ≤ steps D) ∧ (((B : ℝ) ^ 4) ^ 2 ≤ (τ : ℝ) ^ (2 ^ steps D)) ∧
      (4 * α * ((D + 1).factorial * α ^ D) < (B : ℝ) ^ 2) := by
  intro K τ B α
  have hUK : U ≤ K :=
    (Nat.le_pow (show 0 < D by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos D))
  have hK : 0 < K := by omega
  have hbase : 4 * ((D + 1) * K) < τ := by
    change 4 * ((D + 1) * K) < 32 * (D + 1) * K
    rw [mul_assoc 32]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  have hτ : K < τ := by
    rw [add_mul, one_mul] at hbase
    omega
  have hτ₂ : 2 ≤ τ := by omega
  have hB : τ ≤ B := Nat.le_pow (by positivity)
  have hB₂ := hτ₂.trans hB
  refine ⟨Nat.mul_le_mul_left _ hUK, hτ, hτ₂, hB₂, ?_,
    Nat.clog_pos (by decide) (steps_arg_gt_one D), ?_, ?_⟩
  · rw [add_mul, one_mul] at hbase
    omega
  · have hpow : (B ^ 4) ^ 2 ≤ τ ^ (2 ^ steps D) := by
      calc
        (B ^ 4) ^ 2 = τ ^ (8 * (D + 1) ^ 2) := by
          change ((τ ^ ((D + 1) ^ 2)) ^ 4) ^ 2 = _
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.le_pow_clog (by decide) _)
    exact_mod_cast hpow
  · have hfac : 4 * (D + 1).factorial < B := by
      have hfacK : D.factorial ≤ K := Nat.le_mul_of_pos_right _ (by positivity)
      rw [Nat.factorial_succ]
      exact (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hfacK)).trans_lt (hbase.trans_le hB)
    have hα : 2 * τ ^ D ≤ τ ^ (D + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hτ₂
    have hαB : (2 * τ ^ D) ^ (D + 1) ≤ B := by
      change _ ≤ τ ^ ((D + 1) ^ 2)
      rw [sq, pow_mul]
      exact Nat.pow_le_pow_left hα _
    have hwidth : 4 * (2 * τ ^ D) * ((D + 1).factorial * (2 * τ ^ D) ^ D) < B ^ 2 := by
      calc
        _ = 4 * (D + 1).factorial * (2 * τ ^ D) ^ (D + 1) := by rw [pow_succ]; ring
        _ ≤ 4 * (D + 1).factorial * B := Nat.mul_le_mul_left _ hαB
        _ < B ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hfac (by omega)
    dsimp only [α]
    exact_mod_cast hwidth

theorem steps_growth (D : ℕ) : 3 ^ (steps D) ≤ 256 * (D + 1) ^ 4 := by
  have hpos : 0 < steps D := Nat.clog_pos (by decide) (steps_arg_gt_one D)
  have hprev : 2 ^ (steps D).pred < 8 * (D + 1) ^ 2 :=
    Nat.pow_pred_clog_lt_self (by decide) (steps_arg_gt_one D)
  have hpow : 2 ^ steps D ≤ 2 * (8 * (D + 1) ^ 2) := by
    calc
      _ = 2 ^ (steps D).pred.succ := by rw [Nat.succ_pred_eq_of_pos hpos]
      _ ≤ _ := by rw [Nat.pow_succ']; exact Nat.mul_le_mul_left _ hprev.le
  calc
    3 ^ steps D ≤ 4 ^ steps D := Nat.pow_le_pow_left (by decide) _
    _ = (2 ^ steps D) ^ 2 := by rw [← pow_mul, pow_mul']; rfl
    _ ≤ (2 * (8 * (D + 1) ^ 2)) ^ 2 := Nat.pow_le_pow_left hpow _
    _ = 256 * (D + 1) ^ 4 := by ring

end Lumii.Lens
