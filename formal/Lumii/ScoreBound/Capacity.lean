import Lumii.ScoreBound.Layers
import Lumii.ScoreBound.Agreement
import Lumii.ScoreBound.Moment

/-! Bound the number of demands on which one score reaches the target,
assuming it never overestimates the optimum on the binary cube. -/

namespace Lumii.ScoreBound

theorem capacity {D m r : ℕ} (hD : 0 < D) (hm : 0 < m) (hr : 0 < r) {a : ℝ}
    (A : Finset (Choice D m)) (f : Score (Label D m)) (hf : Preserves f)
    (hu : ∀ w, bits w → ∃ x : Point D, f w ≤ prize (captured site x) w)
    (hl : ∀ b ∈ A, 2 * D * a ≤ f (demand b)) :
    (2 * D * a - D - r + 1) * A.card ≤ (D.choose r : ℝ) * (m : ℝ) ^ (D - r) := by
  obtain ⟨c, hc⟩ := layer_bound hD hm A f hf hu
  have hsum :
      (2 * D * a - D - r + 1) * A.card + ∑ b ∈ A, ((D : ℝ) + agreements b c) ≤
        (∑ b ∈ A, f (demand b)) + ∑ b ∈ A, ((agreements b c).choose r : ℝ) := by
    calc
      (2 * D * a - D - r + 1) * A.card + ∑ b ∈ A, ((D : ℝ) + agreements b c)
        = (∑ _b ∈ A, (2 * D * a - D - r + 1)) + ∑ b ∈ A, ((D : ℝ) + agreements b c) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm (A.card : ℝ)]
      _ = ∑ b ∈ A, ((2 * D * a - D - r + 1) + ((D : ℝ) + agreements b c)) :=
          Finset.sum_add_distrib.symm
      _ ≤ ∑ b ∈ A, (f (demand b) + ((agreements b c).choose r : ℝ)) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hnat : agreements b c + 1 ≤ r + (agreements b c).choose r := by
            have := agreement_count (s := agreements b c) hr
            omega
          have hreal : (agreements b c : ℝ) + 1 ≤ (r : ℝ) + ((agreements b c).choose r : ℝ) := by
            exact_mod_cast hnat
          linarith [hl b hb]
      _ = (∑ b ∈ A, f (demand b)) + ∑ b ∈ A, ((agreements b c).choose r : ℝ) :=
          Finset.sum_add_distrib
  have hmom :
      (∑ b ∈ A, ((agreements b c).choose r : ℝ)) ≤ (D.choose r : ℝ) * (m : ℝ) ^ (D - r) := by
    exact_mod_cast agreement_moment (r := r) A c
  linarith

end Lumii.ScoreBound
