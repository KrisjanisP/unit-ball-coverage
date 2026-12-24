import Lumii.PlaneCut.Wall.Starts

/-! Turn gap runs into trapezoids and identify the points they own. -/

open Set Lumii.SphereChart

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical

variable {c : Trapezoid} {H : Finset Key} {g : Gap} {x y : ℝ} {p : Plane}

theorem levels_bounds (h : y ∈ levels c H x) :
    c.band.lower x ≤ y ∧ y ≤ c.band.upper x := by
  obtain ⟨_,hs,rfl⟩ := level_iff.mp h
  exact ⟨hs.lower,hs.upper⟩

theorem levels_sides (H : Finset Key) (hx : x ∈ Ioo c.band.lo c.band.hi) :
    c.band.lower x ∈ levels c H x ∧ c.band.upper x ∈ levels c H x := by
  have h := (c.band.gap x hx).le
  constructor
  · apply level_iff.mpr
    rw [c.lower] at h ⊢
    exact ⟨_,⟨bottom_mem,(rad_pos c.bottom_defined hx).le,by rw [c.lower],h⟩,rfl⟩
  · apply level_iff.mpr
    rw [c.upper] at h ⊢
    exact ⟨_,⟨top_mem,(rad_pos c.top_defined hx).le,h,by rw [c.upper]⟩,rfl⟩

def interval (g : Gap) (x : ℝ) : ℝ × ℝ := (g.1.height x, g.2.height x)

theorem Good.gap (h : Good c H g x) : interval g x ∈ gaps (levels c H x) := by
  have a : AtHeight c H x g.1 := ⟨h.left,h.lo.le,h.bounds.1,h.between.le.trans h.bounds.2⟩
  have b : AtHeight c H x g.2 := ⟨h.right,h.hi.le,h.bounds.1.trans h.between.le,h.bounds.2⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨level_iff.mpr ⟨_,a,rfl⟩,level_iff.mpr ⟨_,b,rfl⟩⟩,
    h.between,?_⟩
  intro y hy hb
  obtain ⟨s,hs,rfl⟩ := level_iff.mp hy
  change g.1.height x < s.height x ∧ s.height x < g.2.height x at hb
  rcases h.only hs.token hs.active hb.1.le hb.2.le with e | e
  · rw [e] at hb; exact lt_irrefl _ hb.1
  · rw [e] at hb; exact lt_irrefl _ hb.2

theorem Good.off (h : Good c H g x) (l : g.1.height x < y) (u : y < g.2.height x) :
    y ∉ levels c H x :=
  fun hy => (Finset.mem_filter.mp h.gap).2.2 y hy ⟨l,u⟩

def free (c : Trapezoid) (H : Finset Key) (p : Plane) : Prop :=
  ∃ g, Good c H g (p 0) ∧ g.1.height (p 0) < p 1 ∧ p 1 < g.2.height (p 0)

theorem free_inside (h : free c H p) :
    p ∈ c.band.region ∧ p 1 ∉ levels c H (p 0) := by
  obtain ⟨_,hg,hl,hu⟩ := h
  exact ⟨⟨hg.within.1,hg.within.2,hg.bounds.1.trans_lt hl,hu.trans_le hg.bounds.2⟩,hg.off hl hu⟩

private theorem side_defined {b : Band} {s : Side}
    (h : ∀ x ∈ Icc b.lo b.hi, 0 ≤ rad s x) : s.defined b := by
  cases s with
  | flat => trivial
  | arc => exact h

def childBand (z : ↥(faces c H)) : Band where
  lo := z.val.2.1
  hi := z.val.2.2
  proper := (face_spec z.property).1
  lower := z.val.1.1.height
  upper := z.val.1.2.height
  lower_cont := height_cont _
  upper_cont := height_cont _
  gap _ hx := ((face_spec z.property).2.2.2 hx : Good c H z.val.1 _).between

def child (z : ↥(faces c H)) : Trapezoid where
  band := childBand z
  bottom := z.val.1.1
  top := z.val.1.2
  lower := rfl
  upper := rfl
  bottom_defined := side_defined (fun _ hx => (face_closed z.property hx).lo)
  top_defined := side_defined (fun _ hx => (face_closed z.property hx).hi)

def children (c : Trapezoid) (H : Finset Key) := emit (faces c H) child

theorem mem_child {z : ↥(faces c H)} :
    p ∈ (child z).band.region ↔ p 0 ∈ Ioo z.val.2.1 z.val.2.2 ∧
      z.val.1.1.height (p 0) < p 1 ∧ p 1 < z.val.1.2.height (p 0) :=
  ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩, fun h => ⟨h.1.1,h.1.2,h.2⟩⟩

theorem children_iff : (∃ d ∈ children c H, p ∈ d.band.region) ↔ free c H p := by
  constructor
  · rintro ⟨d,hd,hp⟩
    obtain ⟨z,rfl⟩ := emit_iff.mp hd
    obtain ⟨hx,hy⟩ := mem_child.mp hp
    exact ⟨z.val.1,(face_spec z.property).2.2.2 hx,hy⟩
  · rintro ⟨g,hg,hl,hu⟩
    have a : c.band.lo ∈ columns c H := Finset.mem_insert_self _ _
    have b : c.band.hi ∈ columns c H := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have sub : domain c H g ⊆ Ioo c.band.lo c.band.hi := fun _ h => h.within
    obtain ⟨z,hz,he,hx⟩ := strip_cover a b (Finset.mem_product.mpr ⟨hg.left,hg.right⟩)
      sub (domain_open c H g) (frontier_column c H g) (x := p 0) hg
    subst g
    let t : ↥(faces c H) := ⟨z,hz⟩
    exact ⟨child t,emit_iff.mpr ⟨t,rfl⟩,mem_child.mpr ⟨hx,hl,hu⟩⟩

theorem children_disjoint (c : Trapezoid) (H : Finset Key) :
    ((children c H).map (fun d => d.band.region)).Pairwise Disjoint := by
  apply emit_disjoint
  intro z w p hp hq
  obtain ⟨hx,l,u⟩ := mem_child.mp hp
  obtain ⟨hy,l',u'⟩ := mem_child.mp hq
  have a : Good c H z.val.1 (p 0) := (face_spec z.property).2.2.2 hx
  have b : Good c H w.val.1 (p 0) := (face_spec w.property).2.2.2 hy
  have he := a.unique b (l.trans u') (l'.trans u)
  exact Subtype.ext (strip_unique (domain_open c H) (frontier_column c H)
    z.property w.property he hx hy)

end
end Lumii.PlaneCut.Wall
