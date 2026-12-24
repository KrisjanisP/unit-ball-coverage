import Lumii.ScoreBound.Agreement
import Lumii.ScoreBound.Layers

/-!
A near-exact fixed-score approximation requires one distinct score per grid choice.
-/

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

theorem demand_cover {D m : ℕ} (hD : 0 < D) (hm : 0 < m) {a : ℝ}
    {F : Finset (Score (Label D m))} (h : Achieves bits a F) (b : Choice D m) :
    ∃ f ∈ F, 2 * D * a ≤ f (demand b) := by
  obtain ⟨f, hf, hle⟩ := (h (demand b) (bits_demand b)).2 (centre b)
  rw [at_centre hD hm b, demand_prize, agreements_self] at hle
  refine ⟨f, hf, ?_⟩
  have heq : 2 * D * a = a * ((D : ℝ) + (D : ℝ)) := by ring
  rw [heq]
  exact hle

theorem near_exact {D m : ℕ} (hD : 0 < D) (hm : 0 < m) {a : ℝ}
    (ha : 4 * (D : ℝ) - 1 < 4 * D * a) (F : Finset (Score (Label D m)))
    (hf : ∀ f ∈ F, Preserves f) (h : Achieves bits a F) : m^D ≤ F.card := by
  choose f hspec using demand_cover hD hm h
  have hinj : Function.Injective f := by
    intro b b' hbb'
    by_contra hne
    obtain ⟨c, hc⟩ := layer_bound hD hm {b, b'} (f b) (hf (f b) (hspec b).1)
      fun w hw => (h w hw).1 (f b) (hspec b).1
    rw [Finset.sum_pair hne, Finset.sum_pair hne] at hc
    have h1 : 2 * D * a ≤ f b (demand b) := (hspec b).2
    have h2 : 2 * D * a ≤ f b (demand b') := by
      rw [hbb']
      exact (hspec b').2
    have hagr_nat : 1 + (agreements b c + agreements b' c) ≤ 2 * D := by
      have := pair_agreements hne c
      omega
    have hagr : ((1 + (agreements b c + agreements b' c) : ℕ) : ℝ) ≤ ((2 * D : ℕ) : ℝ) :=
      Nat.cast_le.mpr hagr_nat
    push_cast at hagr
    linarith
  calc
    m ^ D = (Finset.univ : Finset (Choice D m)).card := by
      rw [Finset.card_univ, choice_card D m]
    _ ≤ F.card :=
      Finset.card_le_card_of_injOn f (by intro b _; exact (hspec b).1)
        (by intro b _ b' _ hbb'; exact hinj hbb')

end
end Lumii.ScoreBound
