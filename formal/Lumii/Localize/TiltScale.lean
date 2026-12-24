import Lumii.ScoreBound.Grid

namespace Lumii.Localize.Tilt
noncomputable section

def T (d N : ℕ) : ℝ := 64 * (d + 1 : ℝ) * (N : ℝ)^2
def R (d N : ℕ) := (T d N)^2 + (2 * (N : ℝ))^2
def A (d N : ℕ) := (T d N)^2 - (2 * (N : ℝ))^2
def H (d N : ℕ) := 2 * T d N * (2 * (N : ℝ))

theorem pythagoras (d N : ℕ) : (R d N)^2 = (A d N)^2 + (H d N)^2 := by
  unfold R A H
  ring

variable {d N : ℕ}

private theorem scale_bounds (d : ℕ) (hN : 0 < N) :
    1 ≤ (N : ℝ) ∧ (N : ℝ) ≤ (N : ℝ)^2 ∧ 64 * (N : ℝ)^2 ≤ T d N := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨h, by nlinarith, ?_⟩
  unfold T
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg (N : ℝ))]

theorem scale_A (d : ℕ) (hN : 0 < N) : 4 * (N : ℝ) + 2 < A d N := by
  obtain ⟨h1, h2, ht⟩ := scale_bounds d hN
  unfold A
  linarith [sq_nonneg (T d N - 1)]

theorem scale_H (d : ℕ) (hN : 0 < N) : 4 * (N : ℝ) + 2 < H d N := by
  obtain ⟨h1, h2, ht⟩ := scale_bounds d hN
  have hT : 0 ≤ T d N := by linarith
  unfold H
  linarith [mul_le_mul_of_nonneg_left h1 hT]

theorem scale_R (d : ℕ) (hN : 0 < N) : H d N + 1 < R d N := by
  obtain ⟨h1, h2, ht⟩ := scale_bounds d hN
  unfold H R
  linarith [sq_nonneg (T d N - 2 * (N : ℝ) - 1)]

theorem scale_gap (d : ℕ) (hN : 0 < N) : A d N + 4 * (N : ℝ) + 1 < R d N := by
  obtain ⟨h1, h2, _⟩ := scale_bounds d hN
  unfold A R
  linarith

theorem margin (d : ℕ) (hN : 0 < N) :
    16 * (d + 1 : ℝ) * (N : ℝ)^2 + 1 < 2 * A d N := by
  obtain ⟨h1, h2, ht⟩ := scale_bounds d hN
  have he : 16 * (d + 1 : ℝ) * (N : ℝ)^2 = T d N / 4 := by unfold T; ring
  unfold A
  linarith [sq_nonneg (T d N - 1)]

theorem tilt (d : ℕ) (hN : 0 < N) : 8 * (N : ℝ) * H d N < 2 * A d N := by
  obtain ⟨h1, h2, ht⟩ := scale_bounds d hN
  have hT : 0 ≤ T d N := by linarith
  unfold H A
  linarith [mul_le_mul_of_nonneg_right ht hT, sq_nonneg (T d N - 1)]

end
end Lumii.Localize.Tilt
