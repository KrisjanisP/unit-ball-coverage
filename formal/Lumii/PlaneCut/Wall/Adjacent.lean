import Mathlib

/-! Consecutive distinct levels partition the complement between the outer levels. -/

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical
open Set

def gaps (Y : Finset ℝ) : Finset (ℝ × ℝ) :=
  (Y ×ˢ Y).filter (fun p => p.1 < p.2 ∧ ∀ z ∈ Y, z ∉ Ioo p.1 p.2)

theorem gaps_cover {Y : Finset ℝ} {a b y : ℝ} (ha : a ∈ Y) (hb : b ∈ Y)
    (hl : a < y) (hu : y < b) (hy : y ∉ Y) :
    ∃ p ∈ gaps Y, y ∈ Ioo p.1 p.2 := by
  let L := Y.filter (fun z => z < y)
  let U := Y.filter (fun z => y < z)
  have hL : L.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hl⟩⟩
  have hU : U.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, hu⟩⟩
  let l := L.max' hL
  let u := U.min' hU
  have hle : l ∈ Y ∧ l < y := Finset.mem_filter.mp (Finset.max'_mem L hL)
  have hue : u ∈ Y ∧ y < u := Finset.mem_filter.mp (Finset.min'_mem U hU)
  refine ⟨(l,u), ?_, ⟨hle.2, hue.2⟩⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨hle.1, hue.1⟩, lt_trans hle.2 hue.2, ?_⟩
  intro z hz hzu
  rcases lt_or_gt_of_ne (show z ≠ y from fun h => hy (h ▸ hz)) with h | h
  · have hm := Finset.le_max' L z (Finset.mem_filter.mpr ⟨hz, h⟩)
    exact (not_lt_of_ge hm) hzu.1
  · have hm := Finset.min'_le U z (Finset.mem_filter.mpr ⟨hz, h⟩)
    exact (not_lt_of_ge hm) hzu.2

theorem gaps_unique {Y : Finset ℝ} {p q : ℝ × ℝ} (hp : p ∈ gaps Y)
    (hq : q ∈ gaps Y) (h : p.1 < q.2) (h' : q.1 < p.2) : p = q := by
  have hp' := Finset.mem_filter.mp hp
  have hq' := Finset.mem_filter.mp hq
  have hpY := Finset.mem_product.mp hp'.1
  have hqY := Finset.mem_product.mp hq'.1
  have heq1 : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · exact False.elim (hp'.2.2 q.1 hqY.1 ⟨hlt, h'⟩)
    · exact heq
    · exact False.elim (hq'.2.2 p.1 hpY.1 ⟨hgt, h⟩)
  have heq2 : p.2 = q.2 := by
    rcases lt_trichotomy p.2 q.2 with hlt | heq | hgt
    · exact False.elim (hq'.2.2 p.2 hpY.2 ⟨h', hlt⟩)
    · exact heq
    · exact False.elim (hp'.2.2 q.2 hqY.2 ⟨h, hgt⟩)
  exact Prod.ext heq1 heq2

end
end Lumii.PlaneCut.Wall
