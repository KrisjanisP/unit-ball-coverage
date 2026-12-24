import Lumii.ScoreBound.Charge
import Lumii.ScoreBound.Critical
import Lumii.ScoreBound.Perturb
import Lumii.ScoreBound.Separate

/-! A shared score cannot be the only qualifying score at a demand:
small increases of a single weight would require too large an increase
in the score at a second demand. Count incidences to conclude. -/

namespace Lumii.ScoreBound
open scoped Classical

theorem real_critical {D m : ℕ} (hD : 0 < D) (hm : 0 < m)
    (F : Finset (Score (Label D m))) (hf : ∀ f ∈ F, Preserves f)
    (h : Achieves (fun w => ∀ i, 0 ≤ w i) (critical D) F) : m^D ≤ F.card := by
  have hbits : Achieves bits (critical D) F := fun w hw => h w (bits_nonneg hw)
  have hcover : ∀ b : Choice D m, ∃ f ∈ F, good b f := by
    intro b
    obtain ⟨f, hfF, hle⟩ := demand_cover hD hm hbits b
    rw [critical_mul hD] at hle
    exact ⟨f, hfF, hle⟩
  have hcap : ∀ f ∈ F, (Finset.univ.filter fun b : Choice D m => good b f).card ≤ 2 :=
    fun f hfF => good_card hD hm f (hf f hfF) fun w hw => (hbits w hw).1 f hfF
  have hunq : ∀ b : Choice D m, b ∉ (∅ : Finset (Choice D m)) →
      ∀ f ∈ F, good b f → (∀ g ∈ F, good b g → g = f) → ∀ c, good c f → c = b := by
    intro b _ f hfF hbf hsole c hcf
    by_contra hcb
    have hbc : b ≠ c := Ne.symm hcb
    have hfu : ∀ w, bits w → ∃ x : Point D, f w ≤ prize (captured site x) w :=
      fun w hw => (hbits w hw).1 f hfF
    have hfb : f (demand b) = 2 * (D : ℝ) - 1 / 2 :=
      shared_value hD hm f (hf f hfF) hfu hbc hbf hcf
    have hfc : f (demand c) = 2 * (D : ℝ) - 1 / 2 :=
      shared_value hD hm f (hf f hfF) hfu hcb hcf hbf
    obtain ⟨v, hv_nonneg, hvb, hvc⟩ := separate hD hm hbc
    have hstep : ∀ n : ℕ, 0 < n →
        ∃ g ∈ F, (2 * (D : ℝ) - 1 / 2) + critical D / (n : ℝ) ≤
          g (demand b + (n : ℝ)⁻¹ • v) := by
      intro n _
      have hw : ∀ i, 0 ≤ (demand b + (n : ℝ)⁻¹ • v) i := by
        intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (bits_nonneg (bits_demand b) i)
          (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (hv_nonneg i))
      obtain ⟨g, hgF, hgle⟩ := (h (demand b + (n : ℝ)⁻¹ • v) hw).2 (centre b)
      rw [hvb (n : ℝ)⁻¹] at hgle
      have heq : (2 * (D : ℝ) - 1 / 2) + critical D / (n : ℝ) =
          critical D * (2 * (D : ℝ) + (n : ℝ)⁻¹) := by
        rw [← critical_mul hD, div_eq_mul_inv]
        ring
      exact ⟨g, hgF, heq.le.trans hgle⟩
    obtain ⟨g, hgF, hgt | ⟨heq, hge⟩⟩ :=
      perturb F hf (demand b) v (2 * (D : ℝ) - 1 / 2) (critical D) hstep
    · have hgf : g = f := hsole g hgF hgt.le
      rw [hgf] at hgt
      linarith
    · have hgf : g = f := hsole g hgF heq.le
      rw [hgf] at hge
      have hpres : f (demand b + v) + f (demand c) = f (demand b) + f (demand c + v) :=
        hf f hfF (demand b + v) (demand c) (demand b) (demand c + v) (by
          funext i
          simp only [Pi.add_apply]
          ring)
      have hwc : ∀ i, 0 ≤ (demand c + v) i := by
        intro i
        simp only [Pi.add_apply]
        exact add_nonneg (bits_nonneg (bits_demand c) i) (hv_nonneg i)
      obtain ⟨x, hx⟩ := (h (demand c + v) hwc).1 f hfF
      linarith [hvc x, (critical_bounds hD).1]
  simpa only [choice_card, Finset.card_empty, Nat.zero_div, Nat.sub_zero] using
    charge F good (∅ : Finset (Choice D m)) hcover hcap hunq

end Lumii.ScoreBound
