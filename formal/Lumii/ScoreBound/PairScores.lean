import Lumii.ScoreBound.PairGrid
import Lumii.ScoreBound.PairCount
import Lumii.ScoreBound.BinaryAxes
import Lumii.ScoreBound.Critical
import Lumii.ScoreBound.InteriorCard

/-! Average adjacent interior pattern scores and retain every boundary
pattern. If no boundary pattern is optimal, a loss of one half suffices. -/

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

theorem pair_scores {D m : ℕ} (hD : 0 < D) (hm : 0 < m) :
    ∃ F : Finset (Score (Label D m)),
      F.card ≤ m^D - (m-2)^D / 2 ∧
      (∀ f ∈ F, ∃ b c : Choice D m, f = fun w => (prize (pattern b) w + prize (pattern c) w)/2) ∧
      Achieves bits (critical D) F := by
  obtain ⟨g, hinv, hout, hadj, hfix⟩ := interior_pairing D m
  let score (b : Choice D m) : Score (Label D m) :=
    fun w => (prize (pattern b) w + prize (pattern (g b)) w) / 2
  let F : Finset (Score (Label D m)) := Finset.univ.image score
  have hscore_inv (b : Choice D m) : score (g b) = score b := by
    funext w
    dsimp only [score]
    rw [hinv b]
    ring
  have hcard : F.card ≤ m ^ D - (m - 2) ^ D / 2 := by
    have h : F.card ≤ Fintype.card (Choice D m) - (interior D m).card / 2 := by
      refine pair_count (interior D m) g ?_ score hscore_inv
      refine le_trans (Finset.card_le_card ?_) hfix
      intro a ha
      simpa only [Finset.mem_filter] using ha
    rw [choice_card D m, interior_card D m] at h
    exact h
  have hform : ∀ f ∈ F, ∃ b c : Choice D m,
      f = fun w => (prize (pattern b) w + prize (pattern c) w) / 2 := by
    intro f hf
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨b, g b, rfl⟩
  refine ⟨F, hcard, hform, ?_⟩
  intro w hw
  constructor
  · intro f hf
    obtain ⟨b, c, rfl⟩ := hform f hf
    rcases le_total (prize (pattern b) w) (prize (pattern c) w) with h | h
    · refine ⟨centre c, ?_⟩
      rw [at_centre hD hm]
      linarith
    · refine ⟨centre b, ?_⟩
      rw [at_centre hD hm]
      linarith
  · have hne : (Finset.univ : Finset (Choice D m)).Nonempty :=
      ⟨fun _ => ⟨0, hm⟩, Finset.mem_univ _⟩
    obtain ⟨b, _, hbmax⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Choice D m)) (fun c => prize (pattern c) w) hne
    have hmax (c : Choice D m) : prize (pattern c) w ≤ prize (pattern b) w :=
      hbmax c (Finset.mem_univ c)
    have hcbounds := critical_bounds hD
    have hbest : ∃ f ∈ F, critical D * prize (pattern b) w ≤ f w := by
      by_cases hinner : ∀ c : Choice D m,
          prize (pattern c) w = prize (pattern b) w → c ∈ interior D m
      · refine ⟨score b, Finset.mem_image_of_mem score (Finset.mem_univ b), ?_⟩
        have h2D : 2 * (D : ℝ) ≤ prize (pattern b) w :=
          inner_value hm w hw b hmax hinner
        have hloss : prize (pattern b) w - 1 / 2 ≤ score b w := by
          dsimp only [score]
          by_cases hgb : g b = b
          · rw [hgb]
            linarith
          · have hstep := adjacent_loss (hadj b hgb) w hw
            linarith
        have hgap : (1 - critical D) * (2 * (D : ℝ)) ≤
            (1 - critical D) * prize (pattern b) w :=
          mul_le_mul_of_nonneg_left h2D (by linarith [hcbounds.2])
        have hcm : 2 * (D : ℝ) * critical D = 2 * (D : ℝ) - 1 / 2 := critical_mul hD
        rw [sub_mul, one_mul, sub_mul, one_mul, mul_comm (critical D) (2 * (D : ℝ)), hcm] at hgap
        linarith
      · push Not at hinner
        obtain ⟨c, hceq, hcout⟩ := hinner
        refine ⟨score c, Finset.mem_image_of_mem score (Finset.mem_univ c), ?_⟩
        have hsc : score c w = prize (pattern b) w := by
          dsimp only [score]
          rw [hout c hcout, hceq]
          ring
        have hb0 : 0 ≤ prize (pattern b) w := by
          unfold prize
          exact Finset.sum_nonneg fun i _ => bits_nonneg hw i
        rw [hsc]
        calc
          critical D * prize (pattern b) w ≤ 1 * prize (pattern b) w :=
            mul_le_mul_of_nonneg_right hcbounds.2.le hb0
          _ = prize (pattern b) w := one_mul _
    intro x
    obtain ⟨f, hfF, hfb⟩ := hbest
    obtain ⟨c, hc⟩ := prize_le_pattern hD hm (bits_nonneg hw) x
    refine ⟨f, hfF, ?_⟩
    have hxc : prize (captured site x) w ≤ prize (pattern b) w := hc.trans (hmax c)
    exact (mul_le_mul_of_nonneg_left hxc (by linarith [hcbounds.1])).trans hfb

end
end Lumii.ScoreBound
