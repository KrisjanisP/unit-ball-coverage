import Lumii.Localize.TiltData

namespace Lumii.Localize.Tilt

private theorem grid_gap {t L k e : ℕ} (ht : 8 * t ≤ L) (he : k < 8 * (e + 1))
    (a c : ℝ) (ha : 0 ≤ a) (hac : a < c) (h : a * (L : ℝ) ≤ c * (k : ℝ)) :
    a * (t : ℝ) < c * ((e + 1 : ℕ) : ℝ) := by
  have ht' : 8 * (t : ℝ) ≤ L := by exact_mod_cast ht
  have he' : (k : ℝ) < 8 * ((e + 1 : ℕ) : ℝ) := by exact_mod_cast he
  have hs := ((mul_le_mul_of_nonneg_left ht' ha).trans h).trans_lt
    (mul_lt_mul_of_pos_left he' (ha.trans_lt hac))
  linarith only [hs]

private theorem grid_power {d m e k L : ℕ} (hm : 0 < m)
    (hL : L < 8 * (d + 1) * m) (he : k < 8 * (e + 1)) :
    1 + k * L ^ d ≤ 16 * (8 * (d + 1)) ^ d * (m ^ d * (e + 1)) := by
  have hp := Nat.mul_le_mul he.le (Nat.pow_le_pow_left hL.le d)
  rw [Nat.mul_pow] at hp
  have hpos : 0 < 8 * (e + 1) * ((8 * (d + 1)) ^ d * m ^ d) := by positivity
  calc
    1 + k * L ^ d ≤ 2 * (8 * (e + 1) * ((8 * (d + 1)) ^ d * m ^ d)) := by omega
    _ = _ := by ring

theorem grid_size {d N k L : ℕ} (hN : 8 * (d + 1) ≤ N) (hk : 0 < k)
    (hkn : k ≤ N) (hl : L ≤ N) :
    ∃ m e r : ℕ, 0 < m ∧ m ≤ N ∧ 2 * e + 1 ≤ k ∧ 2 * d * m + 3 * e + 2 + r = N ∧
      (∀ a c : ℝ, 0 ≤ a → a < c → a * (L : ℝ) ≤ c * (k : ℝ) →
        a * ((d * (m - 1) : ℕ) : ℝ) < c * ((e + 1 : ℕ) : ℝ)) ∧
      1 + k * L ^ d ≤ 16 * (8 * (d + 1)) ^ d * (m ^ d * (e + 1)) := by
  let q := L / (8 * (d + 1))
  let e := k / 8
  have hq : 8 * (d * q) + 8 * q ≤ L := by
    calc
      _ = q * (8 * (d + 1)) := by ring
      _ ≤ L := Nat.div_mul_le_self _ _
  have hL : L < 8 * (d + 1) * (q + 1) := Nat.lt_mul_div_succ L (by positivity)
  have he : k < 8 * (e + 1) := Nat.lt_mul_div_succ k (by decide)
  have he' : 8 * e ≤ k := Nat.mul_div_le k 8
  have hfit : 8 * (2 * d * (q + 1) + 3 * e + 2) ≤ 7 * N := by
    rw [show 2 * d * (q + 1) = 2 * (d * q) + 2 * d by ring]
    omega
  refine ⟨q + 1, e, N - (2 * d * (q + 1) + 3 * e + 2), Nat.succ_pos _, by omega,
    by omega, Nat.add_sub_of_le (by omega), grid_gap ?_ he, grid_power (Nat.succ_pos _) hL he⟩
  rw [Nat.add_sub_cancel]
  omega

end Lumii.Localize.Tilt
