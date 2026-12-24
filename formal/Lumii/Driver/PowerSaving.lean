import Mathlib

/-! A positive exponent saving survives doubling and linear overhead.
The new exponent may be larger when the given bound is sublinear. -/

namespace Lumii.Driver

def Faster (D : ℕ) (T : ℕ → ℕ) : Prop :=
  ∃ a : ℝ, a < (D : ℝ) ∧ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (T n : ℝ) ≤ c * ((n : ℝ) + 1) ^ a

theorem Faster.transfer {D : ℕ} (hD : 2 ≤ D) {T : ℕ → ℕ} (h : Faster D T) (C : ℕ) :
    Faster D (fun n => T (n * 2) + C * (n + 1)) := by
  obtain ⟨a, ha, c, hc, hT⟩ := h
  let b : ℝ := max a 1
  have h2D : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h1D : (1 : ℝ) < (D : ℝ) := by linarith
  have hbD : b < (D : ℝ) := max_lt ha h1D
  have hab : a ≤ b := le_max_left a 1
  have h1b : (1 : ℝ) ≤ b := le_max_right a 1
  have h0b : (0 : ℝ) ≤ b := by linarith
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have h2b : 0 < (2 : ℝ) ^ b := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b
  have hc' : 0 < c * (2 : ℝ) ^ b + (C : ℝ) :=
    add_pos_of_pos_of_nonneg (mul_pos hc h2b) hC0
  refine ⟨b, hbD, c * (2 : ℝ) ^ b + (C : ℝ), hc', fun n => ?_⟩
  have h1 := hT (n * 2)
  push_cast at h1 ⊢
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1_le_2n1 : (1 : ℝ) ≤ (n : ℝ) * 2 + 1 := by linarith
  have h0_le_2n1 : (0 : ℝ) ≤ (n : ℝ) * 2 + 1 := by linarith
  have hle : (n : ℝ) * 2 + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
  have h1_le_n1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have h0_le_n1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hpow : ((n : ℝ) * 2 + 1) ^ a ≤ (2 : ℝ) ^ b * ((n : ℝ) + 1) ^ b :=
    calc
      ((n : ℝ) * 2 + 1) ^ a ≤ ((n : ℝ) * 2 + 1) ^ b :=
        Real.rpow_le_rpow_of_exponent_le h1_le_2n1 hab
      _ ≤ (2 * ((n : ℝ) + 1)) ^ b :=
        Real.rpow_le_rpow h0_le_2n1 hle h0b
      _ = (2 : ℝ) ^ b * ((n : ℝ) + 1) ^ b :=
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h0_le_n1
  have hterm1 : (T (n * 2) : ℝ) ≤ c * ((2 : ℝ) ^ b * ((n : ℝ) + 1) ^ b) :=
    le_trans h1 (mul_le_mul_of_nonneg_left hpow hc.le)
  have hlin : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ b :=
    calc
      (n : ℝ) + 1 = ((n : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((n : ℝ) + 1) ^ b := Real.rpow_le_rpow_of_exponent_le h1_le_n1 h1b
  have hterm2 : (C : ℝ) * ((n : ℝ) + 1) ≤ (C : ℝ) * ((n : ℝ) + 1) ^ b :=
    mul_le_mul_of_nonneg_left hlin hC0
  calc
    (T (n * 2) : ℝ) + (C : ℝ) * ((n : ℝ) + 1)
      ≤ c * ((2 : ℝ) ^ b * ((n : ℝ) + 1) ^ b) + (C : ℝ) * ((n : ℝ) + 1) ^ b :=
        add_le_add hterm1 hterm2
    _ = (c * (2 : ℝ) ^ b + (C : ℝ)) * ((n : ℝ) + 1) ^ b := by ring

theorem Faster.scale {D : ℕ} {T : ℕ → ℕ} (h : Faster D T) (C : ℕ) :
    Faster D (fun n => C * T n) := by
  obtain ⟨a, ha, c, hc, hT⟩ := h
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have hC1 : (0 : ℝ) < (C : ℝ) + 1 := by linarith
  have hc' : 0 < ((C : ℝ) + 1) * c := mul_pos hC1 hc
  refine ⟨a, ha, ((C : ℝ) + 1) * c, hc', fun n => ?_⟩
  push_cast
  have hCle : (C : ℝ) ≤ (C : ℝ) + 1 := by linarith
  have hnn : 0 ≤ c * ((n : ℝ) + 1) ^ a :=
    le_trans (Nat.cast_nonneg (T n)) (hT n)
  calc
    (C : ℝ) * (T n : ℝ) ≤ (C : ℝ) * (c * ((n : ℝ) + 1) ^ a) :=
      mul_le_mul_of_nonneg_left (hT n) hC0
    _ ≤ ((C : ℝ) + 1) * (c * ((n : ℝ) + 1) ^ a) :=
      mul_le_mul_of_nonneg_right hCle hnn
    _ = ((C : ℝ) + 1) * c * ((n : ℝ) + 1) ^ a := by ring

end Lumii.Driver
