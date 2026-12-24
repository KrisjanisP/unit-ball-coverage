import Lumii.ScoreBound.Adjusted
import Lumii.ScoreBound.InteriorCard
import Lumii.ScoreBound.Charge

/-! Count the original scores by the demands their adjusted versions
serve. Strictness on boundary demands prevents them from being shared. -/

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

theorem binary_critical {D m : ℕ} (hD : 0 < D) (hm : 0 < m)
    (F : Finset (Score (Label D m))) (hf : ∀ f ∈ F, Preserves f)
    (h : Achieves bits (critical D) F) :
    m^D - (m-2)^D / 2 ≤ F.card := by
  obtain ⟨hpres, hunder, hcov⟩ := adjusted_valid hD hm F hf h
  rw [← choice_card D m, ← interior_card D m]
  refine charge (A := Choice D m) F (fun b f => good b (adjusted f)) (interior D m) ?_ ?_ ?_
  · intro a
    obtain ⟨f, hfF, hgood, _⟩ := hcov a
    exact ⟨f, hfF, hgood⟩
  · intro f hfF
    exact good_card hD hm (adjusted f) (hpres f hfF) (hunder f hfF)
  · intro a haI f hfF haf huniq b hbf
    obtain ⟨g, hgF, hag, hstrict⟩ := hcov a
    have hgf : g = f := huniq g hgF hag
    have hgt : 2 * (D : ℝ) - 1 / 2 < adjusted f (demand a) := by
      rw [← hgf]
      exact hstrict haI
    by_contra hba
    have hne : a ≠ b := fun hab => hba hab.symm
    have heq : adjusted f (demand a) = 2 * (D : ℝ) - 1 / 2 :=
      shared_value hD hm (adjusted f) (hpres f hfF) (hunder f hfF) hne haf hbf
    linarith

end
end Lumii.ScoreBound
