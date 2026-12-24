import Mathlib

/-! Maximal open intervals with endpoints in a finite set. -/

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical
open Set

def runs (X : Finset ℝ) (U : Set ℝ) : Finset (ℝ × ℝ) :=
  (X ×ˢ X).filter (fun p => p.1 < p.2 ∧ p.1 ∉ U ∧ p.2 ∉ U ∧ Ioo p.1 p.2 ⊆ U)

theorem run_cover {a b : ℝ} {X : Finset ℝ} {U : Set ℝ} (ha : a ∈ X) (hb : b ∈ X)
    (hs : U ⊆ Ioo a b) (ho : IsOpen U)
    (hf : ∀ x ∈ closure U, x ∉ U → x ∈ X) {x : ℝ} (hx : x ∈ U) :
    ∃ p ∈ runs X U, x ∈ Ioo p.1 p.2 := by
  have hax : a < x := (hs hx).1
  have hxb : x < b := (hs hx).2
  have hna : a ∉ U := fun h => (lt_irrefl a) (hs h).1
  have hnb : b ∉ U := fun h => (lt_irrefl b) (hs h).2
  let L := X.filter (fun z => z ∉ U ∧ z < x)
  let R := X.filter (fun z => z ∉ U ∧ x < z)
  have hL : L.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hna, hax⟩⟩
  have hR : R.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, hnb, hxb⟩⟩
  let l := L.max' hL
  let r := R.min' hR
  have hl : l ∈ X ∧ l ∉ U ∧ l < x := Finset.mem_filter.mp (Finset.max'_mem L hL)
  have hr : r ∈ X ∧ r ∉ U ∧ x < r := Finset.mem_filter.mp (Finset.min'_mem R hR)
  have hno : ∀ z ∈ Ioo l r, z ∈ X → z ∉ U → False := by
    intro z hz hzX hzU
    by_cases hzx : z < x
    · have h := Finset.le_max' L z (Finset.mem_filter.mpr ⟨hzX, hzU, hzx⟩)
      linarith [hz.1]
    · have hxz : x < z := lt_of_le_of_ne (le_of_not_gt hzx) (by intro h; subst z; exact hzU hx)
      have h := Finset.min'_le R z (Finset.mem_filter.mpr ⟨hzX, hzU, hxz⟩)
      linarith [hz.2]
  have hsub : Ioo l r ⊆ U := by
    intro y hy
    have hseg : uIcc x y ⊆ Ioo l r := by
      intro z hz
      simp only [uIcc, mem_Icc] at hz
      change min x y ≤ z ∧ z ≤ max x y at hz
      exact ⟨lt_of_lt_of_le (lt_min hl.2.2 hy.1) hz.1,
        lt_of_le_of_lt hz.2 (max_lt hr.2.2 hy.2)⟩
    have hwhole : uIcc x y ⊆ U := isPreconnected_uIcc.subset_of_closure_inter_subset ho
      ⟨x, left_mem_uIcc, hx⟩ (by
        intro z hz
        by_contra hn
        exact hno z (hseg hz.2) (hf z hz.1 hn) hn)
    exact hwhole right_mem_uIcc
  refine ⟨(l, r), ?_, ⟨hl.2.2, hr.2.2⟩⟩
  simp only [runs, Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨hl.1, hr.1⟩, lt_trans hl.2.2 hr.2.2, hl.2.1, hr.2.1, hsub⟩

theorem run_unique {X : Finset ℝ} {U : Set ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ runs X U) (hq : q ∈ runs X U) {x : ℝ}
    (hx : x ∈ Ioo p.1 p.2) (hy : x ∈ Ioo q.1 q.2) : p = q := by
  simp only [runs, Finset.mem_filter, Finset.mem_product] at hp hq
  rcases hp with ⟨_, hpord, hpl, hpr, hpU⟩
  rcases hq with ⟨_, hqord, hql, hqr, hqU⟩
  have hleft : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact False.elim (hql (hpU ⟨h, lt_trans hy.1 hx.2⟩))
    · exact h
    · exact False.elim (hpl (hqU ⟨h, lt_trans hx.1 hy.2⟩))
  have hright : p.2 = q.2 := by
    rcases lt_trichotomy p.2 q.2 with h | h | h
    · exact False.elim (hpr (hqU ⟨lt_trans hy.1 hx.2, h⟩))
    · exact h
    · exact False.elim (hqr (hpU ⟨lt_trans hx.1 hy.2, h⟩))
  exact Prod.ext hleft hright

end
end Lumii.PlaneCut.Wall
