import Lumii.PlaneCut.Wall.Partition
import Lumii.PlaneCut.Reduce.Assembly

/-! The stopped-wall drawing for all parent trapezoids and all finite samples. -/

open Lumii.SphereChart

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical

def drawing : Drawing where
  factor := 124
  features H c := if H = ∅ then [] else features c H
  pieces H c := if H = ∅ then [c] else children c H

theorem drawing_split {C : Reduce.Catalogue Key} (p : Reduce.Parameters C)
    (c : Trapezoid) (H : Finset Key) : Split ((p.assemble drawing).draw H) c := by
  by_cases h : H = ∅
  · subst H
    constructor
    · intro x
      simp [Builder.draw,Reduce.Parameters.assemble,drawing]
    · simp [Plan.parts,Builder.draw,Reduce.Parameters.assemble,drawing]
    · exact fun d _ => ⟨d.band.isOpen,d.band.preconnected,d.band.probe_mem⟩
  · have eq : (p.assemble drawing).draw H = plan H := by
      simp only [Builder.draw,Reduce.Parameters.assemble,drawing,ite_eq_right h,plan]
    rw [eq]
    exact partition c H

theorem drawing_count (c : Trapezoid) (H : Finset Key) :
    ((drawing.pieces H c).length : ℝ) ≤
      32 * (1 + (H.card : ℝ) + unorderedPairCount H c.band.region) := by
  by_cases h : H = ∅
  · subst H
    norm_num [drawing,unorderedPairCount,pairs]
  · simpa only [drawing,ite_eq_right h,children,emit_length] using child_count c H

theorem drawing_total (c : Trapezoid) (H : Finset Key) :
    ((drawing.features H c).length : ℝ) + (drawing.pieces H c).length ≤
      124 * (1 + (H.card : ℝ) + unorderedPairCount H c.band.region) := by
  by_cases h : H = ∅
  · subst H
    norm_num [drawing,unorderedPairCount,pairs]
  · simp only [drawing,ite_eq_right h,unorderedPairCount]
    have hbound : ((features c H).length : ℝ) + (children c H).length ≤
        4 + 124 * (H.card : ℝ) + 30 * (pairs H c.band.region).card := by
      exact_mod_cast output_count c H
    linarith [Nat.cast_nonneg (α := ℝ) (pairs H c.band.region).card]

theorem draws {C : Reduce.Catalogue Key} (p : Reduce.Parameters C) :
    Draws (p.assemble drawing) := by
  refine ⟨Trapezoid.square_region, ?_, fun c H _ _ _ => drawing_split p c H, ?_,
    fun c H _ _ _ => drawing_count c H, fun c H _ _ _ => ?_⟩
  · intro c
    simp [Reduce.Parameters.assemble,drawing]
  · intro c H _ _ _ k hk x hx he
    have hn : H ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨k,hk⟩
    change ∃ f ∈ drawing.features H c, x ∈ f.region
    simpa only [drawing,ite_eq_right hn] using sampled_cut (c := c) hx hk he
  · change _ ≤ ((124 : ℕ) : ℝ) * _
    rw [Nat.cast_ofNat]
    exact drawing_total c H

end
end Lumii.PlaneCut.Wall
