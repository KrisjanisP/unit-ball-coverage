import Lumii.PlaneCut.Wall.Curves

/-!
Inside the open parent, each point is on a sampled rim, in a blocked
vertical gap, or in one open child. The first class is subdivided into
isolated vertices and open arcs. Tangencies are included.
-/

open Set Lumii.SphereChart

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical

variable {c : Trapezoid} {H : Finset Key} {p : Plane}

theorem rim_branch {k : Key} (hp : p ∈ c.band.region) (hk : k ∈ H)
    (he : ‖p - k.1‖^2 = k.2) :
    ∃ u, inside c H (.arc k u) (p 0) ∧ (Side.arc k u).height (p 0) = p 1 := by
  have hz : p 1 ∈ wallContacts (p 0) (c.band.lower (p 0)) (c.band.upper (p 0)) k :=
    (mem_wallContacts_iff _ _ _ _ _).mpr ⟨hp.2.2,by rw [point_eq]; exact he⟩
  have hrad : 0 ≤ k.2 - (p 0 - k.1 0)^2 := by
    rw [norm_sq_plane] at he
    simp only [PiLp.sub_apply] at he
    linarith [sq_nonneg (p 1 - k.1 1)]
  have branch : ∃ u, (Side.arc k u).height (p 0) = p 1 := by
    have hh := (Finset.mem_filter.mp hz).1
    rcases Finset.mem_insert.mp hh with h | h
    · exact ⟨true,by simpa [Side.height,arcPath,point] using h.symm⟩
    · exact ⟨false,by simpa [Side.height,arcPath,point,sub_eq_add_neg] using
        (Finset.mem_singleton.mp h).symm⟩
  obtain ⟨u,h⟩ := branch
  exact ⟨u,⟨mem_tokens.mpr (Or.inr (Or.inr ⟨k,hk,u,rfl⟩)),⟨hp.1,hp.2.1⟩,hrad,
    hp.2.2.1.trans_eq h.symm,h.trans_lt hp.2.2.2⟩,h⟩

theorem level_rim (hp : p ∈ c.band.region) :
    p 1 ∈ levels c H (p 0) ↔ ∃ k ∈ H, ‖p - k.1‖^2 = k.2 := by
  constructor
  · intro hm
    obtain ⟨s,h,he⟩ := level_iff.mp hm
    have i : inside c H s (p 0) := ⟨h.token,⟨hp.1,hp.2.1⟩,h.active,
      hp.2.2.1.trans_eq he.symm,he.trans_lt hp.2.2.2⟩
    obtain ⟨_,hb,ht⟩ := inner_info i
    obtain ⟨k,hk,u,rfl⟩ := from_sample h.token hb ht
    have eq : arcPath k u (p 0) = p := by
      change point (p 0) ((Side.arc k u).height (p 0)) = p
      rw [he,point_eq]
    exact ⟨k,hk,eq ▸ arcPath_on k u (p 0) h.active⟩
  · rintro ⟨k,hk,he⟩
    obtain ⟨_,i,h⟩ := rim_branch hp hk he
    exact level_iff.mpr ⟨_,(inner_info i).1,h⟩

def rims (c : Trapezoid) (H : Finset Key) := vertices c H ++ curves c H
def features (c : Trapezoid) (H : Finset Key) := rims c H ++ verticals c H

/-- Every meeting of two distinct sampled supports inside this parent,
including an isolated tangency, is explicitly emitted as a vertex. -/
theorem contact_vertex {k l : Key} (hp : p ∈ c.band.region)
    (hk : k ∈ H) (hl : l ∈ H) (hne : k ≠ l)
    (ek : ‖p - k.1‖^2 = k.2) (el : ‖p - l.1‖^2 = l.2) :
    Feature.vertex p ∈ features c H := by
  obtain ⟨u,i,h⟩ := rim_branch hp hk ek
  obtain ⟨v,j,e⟩ := rim_branch hp hl el
  have br : (Side.arc k u,p 0) ∈ breaks c H := by
    by_contra hb
    have hdom : p 0 ∈ arcDomain c H (.arc k u) := ⟨i,hb⟩
    have eq := inside_lone hdom _ j.1 j.2.2.1 (h.trans e.symm)
    exact hne (Side.arc.inj eq).1
  have hn := (node_iff (p := p)).mpr ⟨_,br,i,h⟩
  let z : ↥(nodes c H) := ⟨(p 0,p 1),hn⟩
  rw [features,rims]
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  exact emit_iff.mpr ⟨z,congrArg Feature.vertex (point_eq p)⟩

private theorem append_iff {a b : List Feature} :
    (∃ f ∈ a ++ b, p ∈ f.region) ↔
      (∃ f ∈ a, p ∈ f.region) ∨ ∃ f ∈ b, p ∈ f.region := by
  simp only [List.mem_append, or_and_right, exists_or]

theorem rims_iff : (∃ f ∈ rims c H, p ∈ f.region) ↔
    p ∈ c.band.region ∧ p 1 ∈ levels c H (p 0) := by
  rw [rims,append_iff,vertices_iff,curves_iff]
  constructor
  · exact fun h => h.elim node_level fun h => ⟨h.1,h.2.1⟩
  · rintro ⟨hp,hl⟩
    by_cases h : (p 0,p 1) ∈ nodes c H
    · exact Or.inl h
    · exact Or.inr ⟨hp,hl,h⟩

theorem features_iff : (∃ f ∈ features c H, p ∈ f.region) ↔
    p ∈ c.band.region ∧ ¬free c H p := by
  rw [features,append_iff,rims_iff,verticals_iff]
  constructor
  · rintro (⟨h,l⟩ | ⟨h,_,n⟩)
    · exact ⟨h,fun hf => (free_inside hf).2 l⟩
    · exact ⟨h,n⟩
  · rintro ⟨h,n⟩
    by_cases l : p 1 ∈ levels c H (p 0)
    · exact Or.inl ⟨h,l⟩
    · exact Or.inr ⟨h,l,n⟩

theorem sampled_cut (hp : p ∈ c.band.region) {k : Key} (hk : k ∈ H)
    (he : ‖p - k.1‖^2 = k.2) : ∃ f ∈ features c H, p ∈ f.region := by
  rw [features,append_iff,rims_iff]
  exact Or.inl ⟨hp,(level_rim hp).mpr ⟨k,hk,he⟩⟩

private theorem separate {α β : Type*} {S : List α} {T : List β}
    {a : α → Set Plane} {b : β → Set Plane}
    (hs : (S.map a).Pairwise Disjoint) (ht : (T.map b).Pairwise Disjoint)
    (h : ∀ p, (∃ u ∈ S, p ∈ a u) → (∃ v ∈ T, p ∈ b v) → False) :
    (S.map a ++ T.map b).Pairwise Disjoint := by
  apply List.pairwise_append.mpr
  refine ⟨hs,ht,?_⟩
  intro A hA B hB
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hA
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hB
  exact disjoint_left.mpr fun p hp hq => h p ⟨_,hu,hp⟩ ⟨_,hv,hq⟩

theorem features_disjoint (c : Trapezoid) (H : Finset Key) :
    ((features c H).map Feature.region).Pairwise Disjoint := by
  have hr : ((rims c H).map Feature.region).Pairwise Disjoint := by
    rw [rims,List.map_append]
    exact separate (vertices_disjoint c H) (curves_disjoint c H) fun _ hv ha =>
      (curves_iff.mp ha).2.2 (vertices_iff.mp hv)
  rw [features,List.map_append]
  exact separate hr (verticals_disjoint c H) fun _ h v =>
    (verticals_iff.mp v).2.1 (rims_iff.mp h).2

def plan (H : Finset Key) : Plan Trapezoid :=
  ⟨fun d => d.band.region, fun d => d.band.probe, fun d => features d H, fun d => children d H⟩

theorem partition (c : Trapezoid) (H : Finset Key) : Split (plan H) c := by
  constructor
  · intro p
    change p ∈ c.band.region ↔ (∃ f ∈ features c H, p ∈ f.region) ∨
      (∃ d ∈ children c H, p ∈ d.band.region)
    rw [features_iff,children_iff]
    exact ⟨fun h => or_iff_not_imp_right.mpr fun n => ⟨h,n⟩,
      fun h => h.elim And.left fun hf => (free_inside hf).1⟩
  · exact separate (features_disjoint c H) (children_disjoint c H)
      fun _ h j => (features_iff.mp h).2 (children_iff.mp j)
  · exact fun d _ => ⟨d.band.isOpen,d.band.preconnected,d.band.probe_mem⟩

/-- A bound for the complete output, including every extra vertex from
cutting arc interiors at the endpoints of stopped walls. -/
theorem output_count (c : Trapezoid) (H : Finset Key) :
    (features c H).length + (children c H).length ≤
      4 + 124 * H.card + 30 * (pairs H c.band.region).card := by
  simp only [features,rims,vertices,curves,verticals,children,List.length_append,emit_length]
  have := faces_card c H
  have := tokens_card c H
  have := marks_card c H
  have := walls_card c H
  have := arcs_card c H
  have := breaks_card c H
  have := nodes_card c H
  omega

end
end Lumii.PlaneCut.Wall
