import Lumii.PlaneCut.Wall.Runs

/-! A midpoint and all intervening columns suffice to certify an entire run. -/

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical
open Set

def spans (X : Finset ℝ) (U : Set ℝ) : Finset (ℝ × ℝ) :=
  (X ×ˢ X).filter (fun p => p.1 < p.2 ∧ p.1 ∉ U ∧ p.2 ∉ U ∧
    (p.1+p.2)/2 ∈ U ∧ ∀ z ∈ X, z ∈ Ioo p.1 p.2 → z ∈ U)

theorem spans_eq {X : Finset ℝ} {U : Set ℝ} (ho : IsOpen U)
    (hf : ∀ x ∈ closure U, x ∉ U → x ∈ X) : spans X U = runs X U := by
  ext p
  simp only [spans, runs, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨hp, hord, hl, hr, hmid, hno⟩
    refine ⟨hp, hord, hl, hr, ?_⟩
    apply isPreconnected_Ioo.subset_of_closure_inter_subset ho
    · refine ⟨(p.1 + p.2) / 2, ?_, hmid⟩
      constructor <;> linarith
    · intro z hz
      by_contra hn
      exact hn (hno z (hf z hz.1 hn) hz.2)
  · rintro ⟨hp, hord, hl, hr, hsub⟩
    refine ⟨hp, hord, hl, hr, hsub ?_, ?_⟩
    · constructor <;> linarith
    · intro z _ hz
      exact hsub hz

theorem spans_left {X : Finset ℝ} {U : Set ℝ} {p q : ℝ × ℝ}
    (ho : IsOpen U) (hf : ∀ x ∈ closure U, x ∉ U → x ∈ X)
    (hp : p ∈ spans X U) (hq : q ∈ spans X U) (he : p.1 = q.1) : p = q := by
  rw [spans_eq ho hf] at hp hq
  have hpord : p.1 < p.2 := (Finset.mem_filter.mp hp).2.1
  have hqord : q.1 < q.2 := (Finset.mem_filter.mp hq).2.1
  have hmin : p.1 < min p.2 q.2 := lt_min hpord (he ▸ hqord)
  apply run_unique hp hq (x := (p.1 + min p.2 q.2) / 2)
  · constructor
    · linarith
    · have := min_le_left p.2 q.2
      linarith
  · constructor
    · rw [← he]
      linarith
    · have := min_le_right p.2 q.2
      linarith

end
end Lumii.PlaneCut.Wall
