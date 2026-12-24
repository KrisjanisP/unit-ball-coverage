import Mathlib

/-!
Rational inverse square roots and the scalar lens estimates.
-/

namespace Lumii.Lens

def newton (ξ : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    let g := newton ξ n
    g * (3 - (1 + ξ) * g ^ 2) / 2

theorem newton_cast_succ (ξ : ℚ) (n : ℕ) :
    (newton ξ (n + 1) : ℝ) =
      (newton ξ n : ℝ) * (3 - (1 + (ξ : ℝ)) * (newton ξ n : ℝ) ^ 2) / 2 := by
  rw [newton]
  push_cast
  rfl

theorem newton_residual (ξ : ℚ) (n : ℕ) :
    1 - (1 + (ξ : ℝ)) * (newton ξ (n + 1) : ℝ) ^ 2 =
      (1 - (1 + (ξ : ℝ)) * (newton ξ n : ℝ) ^ 2) ^ 2 *
        (3 + (1 - (1 + (ξ : ℝ)) * (newton ξ n : ℝ) ^ 2)) / 4 := by
  rw [newton_cast_succ]
  ring

private theorem residual_bounds {E : ℝ} (hlo : -1 ≤ E) (hhi : E ≤ 1) :
    0 ≤ E ^ 2 * (3 + E) / 4 ∧ E ^ 2 * (3 + E) / 4 ≤ E ^ 2 := by
  constructor
  · have : 0 ≤ 3 + E := by linarith
    positivity
  · linarith [mul_nonneg (sq_nonneg E) (sub_nonneg.mpr hhi)]

/-- After the first step the iterates stay above one half and the
residual is bounded by the initial error bound raised to `2 ^ n`. -/
theorem newton_rate {ξ : ℚ} {τ : ℝ} {n : ℕ} (hξ : 0 ≤ (ξ : ℝ))
    (hξτ : (ξ : ℝ) ≤ 1 / τ) (hτ : 2 ≤ τ) (hn : 1 ≤ n) :
    1 / 2 ≤ (newton ξ n : ℝ) ∧
      0 ≤ 1 - (1 + (ξ : ℝ)) * (newton ξ n : ℝ) ^ 2 ∧
      1 - (1 + (ξ : ℝ)) * (newton ξ n : ℝ) ^ 2 ≤ 1 / τ ^ (2 ^ n) := by
  have hτ₁ : 1 ≤ τ := by linarith
  have hξ₁ : (ξ : ℝ) ≤ 1 := hξτ.trans ((one_div_le_one_div_of_le zero_lt_one hτ₁).trans_eq
    (one_div_one : (1 : ℝ) / 1 = 1))
  induction n, hn using Nat.le_induction with
  | base =>
    constructor
    · rw [newton_cast_succ ξ 0, newton, Rat.cast_one]
      linarith
    · rw [newton_residual ξ 0, newton, Rat.cast_one, one_pow, mul_one, sub_add_cancel_left]
      obtain ⟨h0, hsq⟩ := residual_bounds (E := -(ξ : ℝ)) (by linarith) (by linarith)
      refine ⟨h0, hsq.trans ?_⟩
      rw [neg_sq, pow_one, ← one_pow 2 (M := ℝ), ← div_pow]
      exact pow_le_pow_left₀ hξ hξτ 2
  | succ m _ ih =>
    obtain ⟨hg, h0, hE⟩ := ih
    constructor
    · rw [newton_cast_succ]
      have hpos : 0 ≤ (newton ξ m : ℝ) := by linarith
      linarith [mul_nonneg hpos h0]
    · rw [newton_residual]
      have h1 := hE.trans ((one_div_le_one_div_of_le zero_lt_one
        (one_le_pow₀ hτ₁)).trans_eq one_div_one)
      obtain ⟨hnext, hsq⟩ := residual_bounds (le_trans (by norm_num : (-1 : ℝ) ≤ 0) h0) h1
      refine ⟨hnext, hsq.trans ((pow_le_pow_left₀ h0 hE 2).trans_eq ?_)⟩
      rw [div_pow, one_pow, ← pow_mul, pow_succ (2 : ℕ) m]

theorem newton_bounds {ξ : ℚ} {τ L : ℝ} {n : ℕ} (hξ : 0 ≤ (ξ : ℝ))
    (hξτ : (ξ : ℝ) ≤ 1 / τ) (hτ : 2 ≤ τ) (hn : 1 ≤ n)
    (hL : 1 ≤ L) (hsteps : L ^ 2 ≤ τ ^ (2 ^ n)) :
    1 / 2 ≤ (newton ξ n : ℝ) ∧
      0 ≤ 1 - (1 + (ξ : ℝ)) * (newton ξ n : ℝ) ^ 2 ∧
      1 - (1 + (ξ : ℝ)) * (newton ξ n : ℝ) ^ 2 ≤ 1 / L ^ 2 := by
  obtain ⟨hg, h0, hE⟩ := newton_rate hξ hξτ hτ hn
  exact ⟨hg, h0, hE.trans (one_div_le_one_div_of_le (by positivity) hsteps)⟩

variable {B L R d α g ξ z l δ κ : ℝ}

/-- Squared radius left over after displacing a site, and the resulting width. -/
theorem lens_bounds (hB : 1 < B) (hL : L = B ^ 4) (hR : R = L + B ^ 2 / L)
    (hd : 0 < d) (hdα : d ≤ α) (hg : 1 / 2 ≤ g) (hz : z = d ^ 2 * (1 + ξ))
    (hl : l = L * g / d) (hδ : δ = R ^ 2 - l ^ 2 * z)
    (h0 : 0 ≤ 1 - (1 + ξ) * g ^ 2) (hE : 1 - (1 + ξ) * g ^ 2 ≤ 1 / L ^ 2) :
    0 < R ∧ 0 < l ∧ 2 * B ^ 2 ≤ δ ∧ δ ≤ 4 * B ^ 2 ∧ δ / (2 * l) ≤ 4 * α / B ^ 2 := by
  have hB0 : 0 < B := by linarith
  have hL0 : 0 < L := by rw [hL]; positivity
  have hg0 : 0 < g := by linarith
  have hα : 0 < α := hd.trans_le hdα
  have heq : δ = 2 * B ^ 2 + 1 / B ^ 4 + L ^ 2 * (1 - (1 + ξ) * g ^ 2) := by
    rw [hδ, hR, hl, hz, hL]
    field_simp
    ring
  have hlo : 2 * B ^ 2 ≤ δ := by
    rw [heq]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
      (mul_nonneg (sq_nonneg L) h0)
  have hhi : δ ≤ 4 * B ^ 2 := by
    have hsmall : 1 / B ^ 4 ≤ 1 := (one_div_le_one_div_of_le zero_lt_one
      (one_le_pow₀ hB.le)).trans_eq one_div_one
    have herr := (le_div_iff₀ (by positivity : 0 < L ^ 2)).mp hE
    linarith [one_le_pow₀ hB.le (n := 2)]
  refine ⟨by rw [hR]; positivity, by rw [hl]; positivity, hlo, hhi, ?_⟩
  calc
    δ / (2 * l) = d * δ / (B ^ 4 * (2 * g)) := by
      rw [hl, hL]
      field_simp
    _ ≤ α * (4 * B ^ 2) / (B ^ 4 * 1) := by
      have hδ0 : 0 ≤ δ := le_trans (by positivity) hlo
      gcongr
      linarith
    _ = 4 * α / B ^ 2 := by field_simp

theorem one_lt_scale_mul_norm_sq (hB : 2 ≤ B) (hL : L = B ^ 4) (hd : 1 ≤ d)
    (hg : 1 / 2 ≤ g) (hξ : 0 ≤ ξ) (hz : z = d ^ 2 * (1 + ξ)) (hl : l = L * g / d) :
    1 < l * z := by
  have hd0 : 0 < d := by linarith
  calc
    1 < (2 : ℝ) ^ 4 * (1 / 2) * 1 * (1 + 0) := by norm_num
    _ ≤ B ^ 4 * g * d * (1 + ξ) := by gcongr
    _ = l * z := by rw [hl, hz, hL]; field_simp

theorem width_lt (hκ : 0 < κ) (hsmall : 4 * α * κ < B ^ 2)
    (hwidth : δ / (2 * l) ≤ 4 * α / B ^ 2) : δ / (2 * l) < 1 / κ := by
  apply hwidth.trans_lt
  rcases (sq_nonneg B).eq_or_lt with hB | hB
  · rw [← hB, div_zero]
    positivity
  · exact (div_lt_div_iff₀ hB hκ).mpr (by simpa using hsmall)

end Lumii.Lens
