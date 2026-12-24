import Lumii.ScoreBound.Capacity
import Lumii.ScoreBound.Near

/-! Every demand must be served by some score. Sum the bound for one
score and cancel the number of free choices on the other axes. -/

namespace Lumii.ScoreBound

theorem approximation_lower {D m r : ℕ} (hD : 0 < D) (hm : 0 < m) (hr : 0 < r)
    (hrD : r ≤ D) {a : ℝ} (ha : 0 < 2 * D * a - D - r + 1)
    (F : Finset (Score (Label D m))) (hf : ∀ f ∈ F, Preserves f)
    (h : Achieves bits a F) :
    (2 * D * a - D - r + 1) * (m : ℝ) ^ r ≤ (D.choose r : ℝ) * F.card := by
  classical
  let A (f : Score (Label D m)) : Finset (Choice D m) :=
    Finset.univ.filter fun b => 2 * D * a ≤ f (demand b)
  have hcov : (Finset.univ : Finset (Choice D m)) ⊆ F.biUnion A := by
    intro b _
    obtain ⟨f, hfF, hle⟩ := demand_cover hD hm h b
    exact Finset.mem_biUnion.mpr ⟨f, hfF, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hle⟩⟩
  have hcard_nat : m ^ D ≤ ∑ f ∈ F, (A f).card := by
    calc
      m ^ D = (Finset.univ : Finset (Choice D m)).card := by
        rw [Finset.card_univ, choice_card D m]
      _ ≤ (F.biUnion A).card := Finset.card_le_card hcov
      _ ≤ ∑ f ∈ F, (A f).card := Finset.card_biUnion_le
  have hcard : (m : ℝ) ^ D ≤ ∑ f ∈ F, ((A f).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hmul :
      (2 * D * a - D - r + 1) * (m : ℝ) ^ D ≤
        (D.choose r : ℝ) * (m : ℝ) ^ (D - r) * F.card := by
    calc
      (2 * D * a - D - r + 1) * (m : ℝ) ^ D
        ≤ (2 * D * a - D - r + 1) * ∑ f ∈ F, ((A f).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard ha.le
      _ = ∑ f ∈ F, (2 * D * a - D - r + 1) * ((A f).card : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ _f ∈ F, (D.choose r : ℝ) * (m : ℝ) ^ (D - r) := by
          refine Finset.sum_le_sum fun f hfF => ?_
          exact capacity hD hm hr (A f) f (hf f hfF) (fun w hw => (h w hw).1 f hfF)
            (fun b hb => (Finset.mem_filter.mp hb).2)
      _ = (D.choose r : ℝ) * (m : ℝ) ^ (D - r) * F.card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm (F.card : ℝ)]
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ (D - r) :=
    pow_pos (Nat.cast_pos.mpr hm) _
  have hexp : r + (D - r) = D := by omega
  apply (mul_le_mul_iff_left₀ hm_pos).mp
  calc
    (2 * D * a - D - r + 1) * (m : ℝ) ^ r * (m : ℝ) ^ (D - r)
      = (2 * D * a - D - r + 1) * (m : ℝ) ^ D := by
        rw [mul_assoc, ← pow_add, hexp]
    _ ≤ (D.choose r : ℝ) * (m : ℝ) ^ (D - r) * F.card := hmul
    _ = (D.choose r : ℝ) * F.card * (m : ℝ) ^ (D - r) := by
        rw [mul_right_comm]

end Lumii.ScoreBound
