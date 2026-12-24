import Mathlib

/-! A logarithmic saving for all lengths, including zero and one.
The square of the logarithm also pays for sorting in the planar transfer. -/

namespace Lumii.Driver

def LogSaving (D : ℕ) (T : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, T n * (Nat.clog 2 n + 1) ≤ c * (n + 1) ^ D

theorem clog_square (n : ℕ) : (Nat.clog 2 n + 1) ^ 2 ≤ 8 * (n + 1) := by
  set k := Nat.clog 2 n
  by_cases hk : k < 2
  · have h1 : (k + 1) ^ 2 ≤ 4 := by
      have hk1 : k + 1 ≤ 2 := by omega
      calc
        (k + 1) ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left hk1 2
        _ = 4 := by decide
    exact Nat.le_trans h1 (by omega)
  · have hk2 : 2 ≤ k := by omega
    have hpow : 2 ^ (k - 1) < n := by
      apply Nat.pow_lt_of_lt_clog
      change k - 1 < k
      omega
    have hkey : ∀ m, 2 ≤ m → (m + 1) ^ 2 ≤ 8 * 2 ^ (m - 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        have hstep : (m + 2) ^ 2 ≤ 2 * (m + 1) ^ 2 := by
          have hmul : m * 2 ≤ m * m := Nat.mul_le_mul_left m hm
          have h1 : (m + 2) ^ 2 = m * m + 4 * m + 4 := by ring
          have h2 : 2 * (m + 1) ^ 2 = 2 * (m * m) + 4 * m + 2 := by ring
          rw [h1, h2]
          nlinarith
        have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
        calc
          (m + 1 + 1) ^ 2 = (m + 2) ^ 2 := by ring
          _ ≤ 2 * (m + 1) ^ 2 := hstep
          _ ≤ 2 * (8 * 2 ^ (m - 1)) := Nat.mul_le_mul_left 2 ih
          _ = 8 * (2 ^ (m - 1) * 2) := by ring
          _ = 8 * 2 ^ ((m - 1) + 1) := by rw [Nat.pow_succ]
          _ = 8 * 2 ^ (m + 1 - 1) := by rw [hsub]
    calc
      (k + 1) ^ 2 ≤ 8 * 2 ^ (k - 1) := hkey k hk2
      _ ≤ 8 * (n + 1) := Nat.mul_le_mul_left 8 (Nat.le_succ_of_le (Nat.le_of_lt hpow))

theorem LogSaving.transfer {D : ℕ} (hD : 2 ≤ D) {T : ℕ → ℕ} (h : LogSaving D T) (C : ℕ) :
    LogSaving D (fun n => T (n * 2) + C * (n + 1)) := by
  rcases h with ⟨c, hc, hT⟩
  refine ⟨c * 2 ^ D + C * 8, ?_, ?_⟩
  · have hpos : 0 < c * 2 ^ D := Nat.mul_pos hc (Nat.pow_pos (by decide : 0 < 2))
    exact Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _)
  · intro n
    have hlog : Nat.clog 2 n ≤ Nat.clog 2 (n * 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hbase : n * 2 + 1 ≤ 2 * (n + 1) := by omega
    have h1 : T (n * 2) * (Nat.clog 2 n + 1) ≤ c * 2 ^ D * (n + 1) ^ D := by
      calc
        T (n * 2) * (Nat.clog 2 n + 1)
            ≤ T (n * 2) * (Nat.clog 2 (n * 2) + 1) :=
              Nat.mul_le_mul_left _ (Nat.succ_le_succ hlog)
        _ ≤ c * (n * 2 + 1) ^ D := hT (n * 2)
        _ ≤ c * (2 * (n + 1)) ^ D :=
              Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase D)
        _ = c * (2 ^ D * (n + 1) ^ D) := by rw [mul_pow]
        _ = c * 2 ^ D * (n + 1) ^ D := by ring
    have hlin : Nat.clog 2 n + 1 ≤ 8 * (n + 1) := by
      have hsq : Nat.clog 2 n + 1 ≤ (Nat.clog 2 n + 1) ^ 2 := by
        calc
          Nat.clog 2 n + 1 = (Nat.clog 2 n + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (Nat.clog 2 n + 1) * (Nat.clog 2 n + 1) :=
            Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))
          _ = (Nat.clog 2 n + 1) ^ 2 := (Nat.pow_two _).symm
      exact Nat.le_trans hsq (clog_square n)
    have hpowD : (n + 1) ^ 2 ≤ (n + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos n) hD
    have h2 : C * (n + 1) * (Nat.clog 2 n + 1) ≤ C * 8 * (n + 1) ^ D := by
      calc
        C * (n + 1) * (Nat.clog 2 n + 1)
            ≤ C * (n + 1) * (8 * (n + 1)) := Nat.mul_le_mul_left _ hlin
        _ = C * 8 * (n + 1) ^ 2 := by ring
        _ ≤ C * 8 * (n + 1) ^ D := Nat.mul_le_mul_left _ hpowD
    calc
      (T (n * 2) + C * (n + 1)) * (Nat.clog 2 n + 1)
          = T (n * 2) * (Nat.clog 2 n + 1) + C * (n + 1) * (Nat.clog 2 n + 1) :=
            Nat.add_mul _ _ _
      _ ≤ c * 2 ^ D * (n + 1) ^ D + C * 8 * (n + 1) ^ D := Nat.add_le_add h1 h2
      _ = (c * 2 ^ D + C * 8) * (n + 1) ^ D := by ring

theorem LogSaving.scale {D : ℕ} {T : ℕ → ℕ} (h : LogSaving D T) (C : ℕ) :
    LogSaving D (fun n => C * T n) := by
  rcases h with ⟨c, _, hT⟩
  refine ⟨C * c + 1, Nat.succ_pos _, fun n => ?_⟩
  calc
    C * T n * (Nat.clog 2 n + 1)
        = C * (T n * (Nat.clog 2 n + 1)) := Nat.mul_assoc C (T n) _
    _ ≤ C * (c * (n + 1) ^ D) := Nat.mul_le_mul_left C (hT n)
    _ = C * c * (n + 1) ^ D := (Nat.mul_assoc C c _).symm
    _ ≤ (C * c + 1) * (n + 1) ^ D := Nat.mul_le_mul_right _ (Nat.le_succ _)

end Lumii.Driver
