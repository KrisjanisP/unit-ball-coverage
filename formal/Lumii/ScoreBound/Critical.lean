import Lumii.ScoreBound.Capacity
import Lumii.ScoreBound.Near

/-! At the threshold `1 - 1/(4D)` a score can serve at most two demands.
If it serves two, it is exactly at the threshold on each of them. -/

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

def critical (D : ℕ) : ℝ := 1 - 1 / (4 * (D : ℝ))

def good {D m : ℕ} (b : Choice D m) (f : Score (Label D m)) : Prop :=
  2 * (D : ℝ) - 1 / 2 ≤ f (demand b)

theorem critical_mul {D : ℕ} (hD : 0 < D) : 2 * D * critical D = 2 * (D : ℝ) - 1 / 2 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have h4D : 4 * (D : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hinv : 1 / (4 * (D : ℝ)) * (4 * (D : ℝ)) = 1 := div_mul_cancel₀ (1 : ℝ) h4D
  unfold critical
  calc
    2 * (D : ℝ) * (1 - 1 / (4 * (D : ℝ)))
      = 2 * (D : ℝ) - (1 / 2) * (1 / (4 * (D : ℝ)) * (4 * (D : ℝ))) := by ring
    _ = 2 * (D : ℝ) - 1 / 2 := by rw [hinv, mul_one]

theorem critical_bounds {D : ℕ} (hD : 0 < D) : 1 / 2 < critical D ∧ critical D < 1 := by
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hD
  have h2D : (0 : ℝ) ≤ 2 * (D : ℝ) := by linarith
  have hmul := critical_mul hD
  constructor
  · exact lt_of_mul_lt_mul_left
      (by linarith : 2 * (D : ℝ) * (1 / 2) < 2 * (D : ℝ) * critical D) h2D
  · exact lt_of_mul_lt_mul_left
      (by linarith : 2 * (D : ℝ) * critical D < 2 * (D : ℝ) * 1) h2D

theorem good_card {D m : ℕ} (hD : 0 < D) (hm : 0 < m) (f : Score (Label D m)) (hf : Preserves f)
    (hu : ∀ w, bits w → ∃ x : Point D, f w ≤ prize (captured site x) w) :
    (Finset.univ.filter fun b => good b f).card ≤ 2 := by
  let A : Finset (Choice D m) := Finset.univ.filter fun b => good b f
  have hcap := capacity (r := D) (a := critical D) hD hm hD A f hf hu fun b hb => by
    rw [critical_mul hD]
    exact (Finset.mem_filter.mp hb).2
  have hhalf : 2 * (D : ℝ) - 1 / 2 - (D : ℝ) - (D : ℝ) + 1 = 1 / 2 := by ring
  rw [critical_mul hD, hhalf, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero] at hcap
  have hle : (A.card : ℝ) ≤ 2 := by linarith
  exact_mod_cast hle

theorem shared_value {D m : ℕ} (hD : 0 < D) (hm : 0 < m) (f : Score (Label D m))
    (hf : Preserves f) (hu : ∀ w, bits w → ∃ x : Point D, f w ≤ prize (captured site x) w)
    {b c : Choice D m} (hne : b ≠ c) (hb : good b f) (hc : good c f) :
    f (demand b) = 2 * (D : ℝ) - 1 / 2 := by
  obtain ⟨d, hd⟩ := layer_bound hD hm {b, c} f hf hu
  rw [Finset.sum_pair hne, Finset.sum_pair hne] at hd
  have hagr_nat : 1 + (agreements b d + agreements c d) ≤ 2 * D := by
    have := pair_agreements hne d
    omega
  have hagr : ((1 + (agreements b d + agreements c d) : ℕ) : ℝ) ≤ ((2 * D : ℕ) : ℝ) :=
    Nat.cast_le.mpr hagr_nat
  push_cast at hagr
  unfold good at hb hc
  linarith

end
end Lumii.ScoreBound
