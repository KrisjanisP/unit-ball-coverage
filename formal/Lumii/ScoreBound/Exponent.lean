import Lumii.ScoreBound.Ratio

/-! The natural ceiling gives zero for ratios at most one half.
At each upper endpoint the smaller exponent still suffices. -/

namespace Lumii.ScoreBound

noncomputable def exponent (D : ℕ) (a : ℝ) : ℕ :=
  ⌈(2 * a - 1) * (D : ℝ)⌉₊

theorem exponent_spec {D : ℕ} (hD : 0 < D) {a : ℝ} (ha : a ≤ 1) :
    let r := exponent D a
    r ≤ D ∧ a ≤ ((D : ℝ) + r) / (2 * D) ∧
      (0 < r → 0 < 2 * D * a - D - r + 1) ∧ (r = 0 ↔ a ≤ 1 / 2) := by
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [exponent, Nat.ceil_le]
    have hmul : (2 * a - 1) * (D : ℝ) ≤ 1 * (D : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hD'.le
    linarith
  · have h2D : (0 : ℝ) < 2 * D := by linarith
    rw [le_div_iff₀ h2D]
    have hceil : (2 * a - 1) * (D : ℝ) ≤ (exponent D a : ℝ) := Nat.le_ceil _
    linarith only [hceil]
  · intro hr
    have hsub : exponent D a - 1 < ⌈(2 * a - 1) * (D : ℝ)⌉₊ :=
      Nat.sub_lt hr Nat.zero_lt_one
    have hlt : ((exponent D a - 1 : ℕ) : ℝ) < (2 * a - 1) * (D : ℝ) :=
      Nat.lt_ceil.mp hsub
    rw [Nat.cast_pred hr] at hlt
    linarith only [hlt]
  · constructor
    · intro hr
      by_contra hle
      have hpos : 0 < (2 * a - 1) * (D : ℝ) := mul_pos (by linarith) hD'
      have hrpos : 0 < exponent D a := Nat.ceil_pos.mpr hpos
      omega
    · intro hle
      rw [exponent, Nat.ceil_eq_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hD'.le

theorem exponent_at {D r : ℕ} (hD : 0 < D) :
    exponent D (((D : ℝ) + r) / (2 * D)) = r := by
  have hD' : (D : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD).ne'
  have h : (2 * (((D : ℝ) + r) / (2 * D)) - 1) * (D : ℝ) = (r : ℝ) := by
    field_simp
    ring
  rw [exponent, h, Nat.ceil_natCast]

end Lumii.ScoreBound
