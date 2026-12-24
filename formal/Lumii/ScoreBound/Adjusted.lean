import Lumii.ScoreBound.Interior
import Lumii.ScoreBound.Critical

/-! Restore the contribution common to all patterns after evaluating
each score on the clipped binary input. This makes the approximation
strict on the demand for any pattern with an endpoint coordinate. -/

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

private theorem clip_add {D m : ℕ} (u v : Label D m → ℝ) :
    clip (u + v) = clip u + clip v := by
  funext i
  by_cases hi : i ∈ universal D m <;> simp [clip, hi]

private theorem bits_clip {D m : ℕ} {w : Label D m → ℝ} (hw : bits w) : bits (clip w) := by
  intro i
  by_cases hi : i ∈ universal D m
  · simp [clip, hi]
  · simpa [clip, hi] using hw i

private theorem prize_preserves {I : Type} (S : Finset I) : Preserves (prize S) := by
  intro a b c d hab
  simp only [prize, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => congrFun hab i

theorem adjusted_valid {D m : ℕ} (hD : 0 < D) (hm : 0 < m)
    (F : Finset (Score (Label D m))) (hf : ∀ f ∈ F, Preserves f)
    (h : Achieves bits (critical D) F) :
    (∀ f ∈ F, Preserves (adjusted f)) ∧
    (∀ f ∈ F, ∀ w, bits w → ∃ x : Point D, adjusted f w ≤ prize (captured site x) w) ∧
    (∀ b : Choice D m, ∃ f ∈ F, good b (adjusted f) ∧
      (b ∉ interior D m → 2 * (D : ℝ) - 1 / 2 < adjusted f (demand b))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf' a b c d hab
    have hclip : clip a + clip b = clip c + clip d := by
      rw [← clip_add, ← clip_add, hab]
    have hfe := hf f hf' (clip a) (clip b) (clip c) (clip d) hclip
    have hpe := prize_preserves (universal D m) a b c d hab
    unfold adjusted
    linarith
  · intro f hf' w hw
    have hcw : bits (clip w) := bits_clip hw
    obtain ⟨y, hy⟩ := (h (clip w) hcw).1 f hf'
    obtain ⟨c, hc⟩ := prize_le_pattern hD hm (bits_nonneg hcw) y
    refine ⟨centre c, ?_⟩
    have hcp := clip_prize c w
    rw [at_centre hD hm c]
    unfold adjusted
    linarith
  · intro b
    have hcb : bits (clip (demand b)) := bits_clip (bits_demand b)
    obtain ⟨f, hf', hle⟩ := (h (clip (demand b)) hcb).2 (centre b)
    rw [at_centre hD hm b] at hle
    have hdp : prize (pattern b) (demand b) = 2 * (D : ℝ) := by
      rw [demand_prize, agreements_self]
      ring
    have hclip_eq : prize (pattern b) (clip (demand b)) =
        2 * (D : ℝ) - prize (universal D m) (demand b) := by
      linarith [clip_prize b (demand b), hdp]
    rw [hclip_eq] at hle
    have hlower :
        2 * (D : ℝ) - 1 / 2 + (1 - critical D) * prize (universal D m) (demand b) ≤
          adjusted f (demand b) := by
      calc
        2 * (D : ℝ) - 1 / 2 + (1 - critical D) * prize (universal D m) (demand b)
          = 2 * (D : ℝ) * critical D + (1 - critical D) * prize (universal D m) (demand b) := by
            rw [critical_mul hD]
        _ = critical D * (2 * (D : ℝ) - prize (universal D m) (demand b)) +
              prize (universal D m) (demand b) := by ring
        _ ≤ f (clip (demand b)) + prize (universal D m) (demand b) := by linarith
        _ = adjusted f (demand b) := rfl
    have hcrit : 0 < 1 - critical D := by linarith [(critical_bounds hD).2]
    have huniv_nonneg : 0 ≤ prize (universal D m) (demand b) :=
      Finset.sum_nonneg fun i _ => bits_nonneg (bits_demand b) i
    refine ⟨f, hf', ?_, ?_⟩
    · have hprod : 0 ≤ (1 - critical D) * prize (universal D m) (demand b) :=
        mul_nonneg hcrit.le huniv_nonneg
      unfold good
      linarith
    · intro hb
      obtain ⟨j, hj⟩ : ∃ j, ¬ (0 < (b j).val ∧ (b j).val + 1 < m) := by
        by_contra h'
        refine hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, fun j => ?_⟩)
        by_contra hj
        exact h' ⟨j, hj⟩
      have hex : ∃ i ∈ universal D m, demand b i = 1 := by
        by_cases h0 : (b j).val = 0
        · exact ⟨(j, b j, true), by simp [universal, h0], by simp [demand]⟩
        · have hlast : (b j).val + 1 = m := by
            have hlt := (b j).isLt
            have hnot : ¬ (b j).val + 1 < m := fun h' => hj ⟨Nat.pos_of_ne_zero h0, h'⟩
            omega
          exact ⟨(j, b j, false), by simp [universal, hlast], by simp [demand]⟩
      obtain ⟨i, hi, hdi⟩ := hex
      have hge1 : 1 ≤ prize (universal D m) (demand b) := by
        have h1 : demand b i ≤ prize (universal D m) (demand b) :=
          Finset.single_le_sum (f := demand b) (fun k _ => bits_nonneg (bits_demand b) k) hi
        linarith
      have hprod : 0 < (1 - critical D) * prize (universal D m) (demand b) :=
        mul_pos hcrit (by linarith)
      linarith

end
end Lumii.ScoreBound
