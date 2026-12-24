import Lumii.PlaneCut.Wall.Vertical
import Lumii.PlaneCut.Wall.ArcRuns
import Lumii.PlaneCut.Wall.Ends

/-!
Group equal vertices by their two coordinates. Off the vertices each
interior height belongs to just one regular sampled arc.
-/

open Set Lumii.SphereChart

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical

variable {c : Trapezoid} {H : Finset Key} {p : Plane}

def vertex (z : ↥(nodes c H)) : Feature := .vertex (point z.val.1 z.val.2)
def vertices (c : Trapezoid) (H : Finset Key) := emit (nodes c H) vertex

theorem mem_vertex {z : ↥(nodes c H)} :
    p ∈ (vertex z).region ↔ (p 0,p 1) = z.val := by
  change p = point z.val.1 z.val.2 ↔ _
  constructor
  · rintro rfl; rfl
  · intro h
    rw [← h,point_eq]

theorem vertices_disjoint (c : Trapezoid) (H : Finset Key) :
    ((vertices c H).map Feature.region).Pairwise Disjoint := by
  apply emit_disjoint
  intro z w p hp hq
  exact Subtype.ext ((mem_vertex.mp hp).symm.trans (mem_vertex.mp hq))

theorem vertices_iff :
    (∃ f ∈ vertices c H, p ∈ f.region) ↔ (p 0,p 1) ∈ nodes c H := by
  constructor
  · rintro ⟨f,hf,hp⟩
    obtain ⟨z,rfl⟩ := emit_iff.mp hf
    rw [mem_vertex.mp hp]; exact z.property
  · intro h
    let z : ↥(nodes c H) := ⟨(p 0,p 1),h⟩
    exact ⟨vertex z,emit_iff.mpr ⟨z,rfl⟩,mem_vertex.mpr rfl⟩

theorem node_iff : (p 0,p 1) ∈ nodes c H ↔
    ∃ s, (s,p 0) ∈ breaks c H ∧ inside c H s (p 0) ∧ s.height (p 0) = p 1 := by
  constructor
  · intro h
    obtain ⟨⟨s,x⟩,hz,he⟩ := Finset.mem_image.mp h
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hz
    obtain ⟨rfl,hh⟩ := Prod.mk.inj he
    exact ⟨s,h1,h2,hh⟩
  · rintro ⟨s,hb,hs,he⟩
    exact Finset.mem_image.mpr ⟨(s,p 0),Finset.mem_filter.mpr ⟨hb,hs⟩,Prod.ext rfl he⟩

theorem node_level (h : (p 0,p 1) ∈ nodes c H) :
    p ∈ c.band.region ∧ p 1 ∈ levels c H (p 0) := by
  obtain ⟨s,_,hs,he⟩ := node_iff.mp h
  have ha := (inner_info hs).1
  obtain ⟨_,hx,_,hl,hu⟩ := hs
  exact ⟨⟨hx.1,hx.2,hl.trans_eq he,he.symm.trans_lt hu⟩,level_iff.mpr ⟨s,ha,he⟩⟩

theorem arc_spec (z : ↥(arcs c H)) :
    z.val.2.1 < z.val.2.2 ∧ Ioo z.val.2.1 z.val.2.2 ⊆ arcDomain c H z.val.1 := by
  obtain ⟨h,_,_,hs⟩ := strip_spec (arc_open c H) (arc_frontier c H) z.property
  exact ⟨h,hs⟩

def branch : Side → Key × Bool
  | .arc k u => (k,u)
  | .flat _ => ((0,0),false)

private theorem actual_branch (z : ↥(arcs c H)) :
    z.val.1 = Side.arc (branch z.val.1).1 (branch z.val.1).2 := by
  obtain ⟨_,hx⟩ := exists_between (arc_spec z).1
  obtain ⟨a,b,t⟩ := inner_info ((arc_spec z).2 hx).1
  obtain ⟨k,_,u,he⟩ := from_sample a.token b t
  rw [he]; rfl

theorem curve_rad (z : ↥(arcs c H)) :
    ∀ x ∈ Ioo z.val.2.1 z.val.2.2,
      0 ≤ (branch z.val.1).1.2 - (x - (branch z.val.1).1.1 0)^2 := by
  intro x hx
  have h := ((arc_spec z).2 hx).1.2.2.1
  rw [actual_branch z] at h
  exact h

def curve (z : ↥(arcs c H)) : Feature :=
  .edge (Edge.arc (branch z.val.1).1 (branch z.val.1).2 z.val.2.1 z.val.2.2
    (arc_spec z).1 (curve_rad z))

def curves (c : Trapezoid) (H : Finset Key) := emit (arcs c H) curve

theorem mem_curve {z : ↥(arcs c H)} :
    p ∈ (curve z).region ↔ p 0 ∈ Ioo z.val.2.1 z.val.2.2 ∧ z.val.1.height (p 0) = p 1 := by
  change p ∈ arcPath (branch z.val.1).1 (branch z.val.1).2 '' Ioo z.val.2.1 z.val.2.2 ↔ _
  have eq (x : ℝ) : arcPath (branch z.val.1).1 (branch z.val.1).2 x =
      point x (z.val.1.height x) := by rw [actual_branch z]; rfl
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [eq]; exact ⟨hx,rfl⟩
  · rintro ⟨hx,he⟩
    exact ⟨p 0,hx,by rw [eq,he,point_eq]⟩

theorem curves_disjoint (c : Trapezoid) (H : Finset Key) :
    ((curves c H).map Feature.region).Pairwise Disjoint := by
  apply emit_disjoint
  intro z w p hp hq
  obtain ⟨hx,h⟩ := mem_curve.mp hp
  obtain ⟨hy,j⟩ := mem_curve.mp hq
  have i := ((arc_spec w).2 hy).1
  have e := inside_lone ((arc_spec z).2 hx) _ i.1 i.2.2.1 (h.trans j.symm)
  exact Subtype.ext (strip_unique (arc_open c H) (arc_frontier c H) z.property w.property e hx hy)

theorem curves_iff :
    (∃ f ∈ curves c H, p ∈ f.region) ↔
      p ∈ c.band.region ∧ p 1 ∈ levels c H (p 0) ∧ (p 0,p 1) ∉ nodes c H := by
  constructor
  · rintro ⟨f,hf,hp⟩
    obtain ⟨z,rfl⟩ := emit_iff.mp hf
    obtain ⟨hx,he⟩ := mem_curve.mp hp
    have h := (arc_spec z).2 hx
    obtain ⟨_,h0,_,hl,hu⟩ := h.1
    refine ⟨⟨h0.1,h0.2,hl.trans_eq he,he.symm.trans_lt hu⟩,
      level_iff.mpr ⟨_,(inner_info h.1).1,he⟩,?_⟩
    intro hn
    obtain ⟨s,hb,i,e⟩ := node_iff.mp hn
    have ht := inside_lone h s i.1 i.2.2.1 (he.trans e.symm)
    exact h.2 (by rw [ht]; exact hb)
  · rintro ⟨hp,hy,hn⟩
    obtain ⟨s,hs,he⟩ := level_iff.mp hy
    have h : inside c H s (p 0) :=
      ⟨hs.token,⟨hp.1,hp.2.1⟩,hs.active,hp.2.2.1.trans_eq he.symm,he.trans_lt hp.2.2.2⟩
    have hd : p 0 ∈ arcDomain c H s := ⟨h,fun hb => hn (node_iff.mpr ⟨s,hb,h,he⟩)⟩
    have a : c.band.lo ∈ columns c H := Finset.mem_insert_self _ _
    have b : c.band.hi ∈ columns c H := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have sub : arcDomain c H s ⊆ Ioo c.band.lo c.band.hi := fun _ h => h.1.2.1
    obtain ⟨z,hz,e,hx⟩ := strip_cover a b hs.token sub (arc_open c H s) (arc_frontier c H s) hd
    subst s
    let t : ↥(arcs c H) := ⟨z,hz⟩
    exact ⟨curve t,emit_iff.mpr ⟨t,rfl⟩,mem_curve.mpr ⟨hx,he⟩⟩

end
end Lumii.PlaneCut.Wall
