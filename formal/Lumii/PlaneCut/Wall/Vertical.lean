import Lumii.PlaneCut.Wall.Children
import Lumii.PlaneCut.Wall.Walls

/-! The vertical open edges own exactly the blocked gaps, once apiece. -/

open Set Lumii.SphereChart

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical

variable {c : Trapezoid} {H : Finset Key} {p : Plane}

theorem point_eq (p : Plane) : point (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> simp [point]

def vertical (w : ↥(walls c H)) : Feature :=
  .edge (Edge.wall w.val.1 w.val.2.1 w.val.2.2
    (Finset.mem_filter.mp (wall_iff.mp w.property).2.2.1).2.1)

def verticals (c : Trapezoid) (H : Finset Key) := emit (walls c H) vertical

theorem mem_vertical {w : ↥(walls c H)} :
    p ∈ (vertical w).region ↔ w.val.1 = p 0 ∧ p 1 ∈ Ioo w.val.2.1 w.val.2.2 := by
  change p ∈ (point w.val.1) '' Ioo w.val.2.1 w.val.2.2 ↔ _
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨rfl,hy⟩
  · rintro ⟨he,h⟩
    exact ⟨p 1,h,by rw [he,point_eq]⟩

theorem verticals_disjoint (c : Trapezoid) (H : Finset Key) :
    ((verticals c H).map Feature.region).Pairwise Disjoint := by
  apply emit_disjoint
  intro z w p hp hq
  obtain ⟨a,l,u⟩ := mem_vertical.mp hp
  obtain ⟨b,l',u'⟩ := mem_vertical.mp hq
  have hg := (wall_iff.mp z.property).2.2.1
  have hj := (wall_iff.mp w.property).2.2.1
  rw [a] at hg
  rw [b] at hj
  exact Subtype.ext (Prod.ext (a.trans b.symm) (gaps_unique hg hj (l.trans u') (l'.trans u)))

theorem verticals_iff :
    (∃ f ∈ verticals c H, p ∈ f.region) ↔
      p ∈ c.band.region ∧ p 1 ∉ levels c H (p 0) ∧ ¬free c H p := by
  constructor
  · rintro ⟨f,hf,hp⟩
    obtain ⟨w,rfl⟩ := emit_iff.mp hf
    obtain ⟨e,hy⟩ := mem_vertical.mp hp
    obtain ⟨_,hx,hg,hb⟩ := wall_iff.mp w.property
    rw [e] at hx hg hb
    obtain ⟨mem,_,clear⟩ := Finset.mem_filter.mp hg
    obtain ⟨a,b⟩ := Finset.mem_product.mp mem
    refine ⟨⟨hx.1,hx.2,(levels_bounds a).1.trans_lt hy.1,hy.2.trans_le (levels_bounds b).2⟩,
      fun h => clear _ h hy,?_⟩
    rintro ⟨g,good,l,u⟩
    have he := gaps_unique good.gap hg (l.trans hy.2) (hy.1.trans u)
    exact hb ⟨g,Finset.mem_product.mpr ⟨good.left,good.right⟩,good,
      congrArg Prod.fst he,congrArg Prod.snd he⟩
  · rintro ⟨hp,hy,hn⟩
    have hx : p 0 ∈ Ioo c.band.lo c.band.hi := ⟨hp.1,hp.2.1⟩
    obtain ⟨l,u⟩ := levels_sides H hx
    obtain ⟨b,hb,hp'⟩ := gaps_cover l u hp.2.2.1 hp.2.2.2 hy
    have h : blocked c H (p 0) b := by
      rintro ⟨g,_,hg,e,d⟩
      exact hn ⟨g,hg,by rw [e]; exact hp'.1,by rw [d]; exact hp'.2⟩
    obtain ⟨_,hm,_⟩ := blocked_mark hx hb h
    let w : ↥(walls c H) := ⟨(p 0,b),wall_iff.mpr ⟨marked_column hm,hx,hb,h⟩⟩
    exact ⟨vertical w,emit_iff.mpr ⟨w,rfl⟩,mem_vertical.mpr ⟨rfl,hp'⟩⟩

end
end Lumii.PlaneCut.Wall
