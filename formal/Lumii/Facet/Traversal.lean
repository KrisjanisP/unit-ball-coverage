import Lumii.Facet.Bends
import Lumii.Facet.Regular
import Lumii.Facet.OldEdge

/-! A geometric witness for a first bounded positive traversal, not a simulation
of the insertion algorithm. Removing the open base keeps both anchors. -/

namespace Lumii.Facet

open Lumii.SphereChart

theorem walk_meets_base :
    walk '' walkRange ∩ baseWalk '' baseRange = {anchor true, anchor false} := by
  rw [baseWalk_image]
  ext x
  rw [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, _, hd⟩
    rcases (walk_added_iff hs).mp hd with rfl | rfl
    · exact .inl walk_start
    · exact .inr walk_finish
  · have h := (neg_lt_self span_pos).le
    rintro (rfl | rfl)
    · exact ⟨⟨_, Set.left_mem_Icc.mpr h, walk_start⟩,
        walk_start ▸ walk_mem (-span), (anchor_spec true).2⟩
    · exact ⟨⟨_, Set.right_mem_Icc.mpr h, walk_finish⟩,
        walk_finish ▸ walk_mem span, (anchor_spec false).2⟩

theorem erase_base :
    walk '' walkRange = boundary \ (baseWalk '' Set.Ioo (-span⁻¹) span⁻¹) := by
  rw [← walk_union_baseWalk]
  apply Set.Subset.antisymm
  · intro x hx
    refine ⟨.inl hx, ?_⟩
    rintro ⟨s, hs, rfl⟩
    have he : baseWalk s ∈ walk '' walkRange ∩ baseWalk '' baseRange :=
      ⟨hx, ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩⟩
    rw [walk_meets_base, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with h | h
    · exact hs.2.ne (baseWalk_injective (h.trans baseWalk_finish.symm))
    · exact hs.1.ne (baseWalk_injective (baseWalk_start.trans h.symm))
  · rintro x ⟨hx | ⟨s, hs, rfl⟩, ho⟩
    · exact hx
    have h := (neg_lt_self span_pos).le
    rcases hs.1.eq_or_lt with rfl | hl
    · exact ⟨_, Set.right_mem_Icc.mpr h, walk_finish.trans baseWalk_start.symm⟩
    rcases hs.2.eq_or_lt with rfl | hr
    · exact ⟨_, Set.left_mem_Icc.mpr h, walk_start.trans baseWalk_finish.symm⟩
    exact (ho ⟨s, ⟨hl, hr⟩, rfl⟩).elim

/-- At both ends of a short directed chord, the radial contractions are
interior points on the right. This does not put the entire face on that side. -/
def RightContractions (face : Set Plane) (f : ℝ → Plane) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ∀ t ∈ I, s < t → t < s + 1 → ∀ r : ℝ, 0 ≤ r → r < 1 →
    (r • f s ∈ face ∧ det2 (f t - f s) (r • f s - f s) < 0) ∧
    (r • f t ∈ face ∧ det2 (f t - f s) (r • f t - f s) < 0)

/-- Initially the unmarked set is all of `anchors`. Choose the upper anchor
`p` first. The walk reaches the still unmarked lower anchor `q`, and the base
returns from `q` to `p`. The edge indices are those used to compute `supports`. -/
structure FirstTraversal : Prop where
  old_component : region peripheral = connectedComponentIn (complement peripheral) 0
  new_component : region off = connectedComponentIn (complement off) 0
  first_pick : anchor true ∈ anchors
  remaining : anchor false ∈ anchors \ {anchor true}
  old_contacts : anchors ∩ frontier (region peripheral) = {anchor true, anchor false}
  same_old_edge : anchor false ∈ connectedComponentIn
    {x | x ∈ frontier (region peripheral) ∧ ‖x‖ = 1 ∧ ¬OldVertex x} (anchor true)
  old_path : walk '' Set.Ioo (-span) span =
    {x | x ∈ frontier (region peripheral) ∧ 1 < dist x added}
  first_hit : ∀ s ∈ Set.Ioo (-span) span, walk s ∉ anchors
  positive_ranges : -span < span ∧ -span⁻¹ < span⁻¹
  continuous : Continuous walk ∧ Continuous baseWalk
  injective : Function.Injective walk ∧ Function.Injective baseWalk
  old_frontier : ∀ s ∈ walkRange, walk s ∈ frontier (region peripheral)
  new_frontier : ∀ s ∈ walkRange, walk s ∈ boundary
  base : baseWalk '' baseRange = {x | x ∈ boundary ∧ dist x added = 1}
  directed : walk (-span) = anchor true ∧ walk span = anchor false
  returning : baseWalk (-span⁻¹) = anchor false ∧ baseWalk span⁻¹ = anchor true
  full : walk '' walkRange ∪ baseWalk '' baseRange = boundary
  meets : walk '' walkRange ∩ baseWalk '' baseRange = {anchor true, anchor false}
  erased : walk '' walkRange = boundary \ (baseWalk '' Set.Ioo (-span⁻¹) span⁻¹)
  base_vertices : ∀ s ∈ baseRange, Vertex (baseWalk s) ↔ s = -span⁻¹ ∨ s = span⁻¹
  old_positive : RightContractions (region peripheral) walk walkRange
  new_positive : RightContractions (region off) walk walkRange
  base_positive : RightContractions (region off) baseWalk baseRange
  bounded : ∀ s ∈ walkRange, dist (walk (-span)) (walk s) < 2
  sorted : StrictMono stop
  vertices : ∀ k, Vertex (walk (stop k))
  cover : ∀ s, s ∈ walkRange ↔ ∃ i : Fin 13, s ∈ Set.Icc (stop i.castSucc) (stop i.succ)
  supported : ∀ i : Fin 13, ∀ s ∈ Set.Icc (stop i.castSucc) (stop i.succ),
    dist (walk s) (old (owner i)) = 1
  interiors : ∀ i : Fin 13, ∀ s ∈ Set.Ioo (stop i.castSucc) (stop i.succ),
    ¬Vertex (walk s) ∧ ∀ j, dist (walk s) (old j) = 1 ↔ j = owner i
  chords : ∀ i, ∃ s t, Short i s t
  signs : ∀ i s t, Short i s t →
    (0 < bend i s t ↔ (owner i).isSome = true) ∧ (bend i s t < 0 ↔ owner i = none)
  has_convex : ∃ i, Convex i
  pairs : ∀ i j, i ≠ j → 0 < dist (centre i) (centre j) ∧ dist (centre i) (centre j) ≠ 2
  poles : ∀ i j, i ≠ j → dist (centre i + pt 0 1) (centre j) ≠ 1 ∧
    dist (centre i + pt 0 (-1)) (centre j) ≠ 1
  triples : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ x,
    ¬ (dist x (centre i) = 1 ∧ dist x (centre j) = 1 ∧ dist x (centre k) = 1)

theorem first_traversal : FirstTraversal where
  old_component := old_face
  new_component := new_face
  first_pick := anchor_mem true
  remaining := ⟨anchor_mem false, anchors_distinct.symm⟩
  old_contacts := old_anchors
  same_old_edge := anchors_same_old_edge
  old_path := old_face_walk
  first_hit := no_earlier_anchor
  positive_ranges := ⟨neg_lt_self span_pos, neg_lt_self (inv_pos.mpr span_pos)⟩
  continuous := ⟨continuous_walk, continuous_baseWalk⟩
  injective := ⟨walk_injective, baseWalk_injective⟩
  old_frontier := old_walk_mem
  new_frontier := fun s _ => walk_mem s
  base := baseWalk_image
  directed := ⟨walk_start, walk_finish⟩
  returning := ⟨baseWalk_start, baseWalk_finish⟩
  full := walk_union_baseWalk
  meets := walk_meets_base
  erased := erase_base
  base_vertices := fun _ hs => baseWalk_vertex_iff hs
  old_positive := fun _ hs _ ht h hn _ => old_right hs ht h hn
  new_positive := fun _ _ _ _ h hn _ => right_walk.short_chord h hn
  base_positive := fun _ _ _ _ h hn _ => right_base.short_chord h hn
  bounded := old_bounded
  sorted := strictMono_stop
  vertices := vertex_stop
  cover := by
    intro s
    refine ⟨arcs_cover s, ?_⟩
    rintro ⟨i, hl, hr⟩
    exact ⟨(strictMono_stop.monotone (Fin.zero_le i.castSucc)).trans hl,
      hr.trans (strictMono_stop.monotone (Fin.le_last i.succ))⟩
  supported := fun i _ hs => arc_support i hs
  interiors := fun i _ hs => ⟨interior_free i hs, arc_unique i hs⟩
  chords := exists_short
  signs := fun _ _ _ h => h.bend_sign
  has_convex := exists_convex
  pairs := fun _ _ h => regular_pair h
  poles := fun _ _ h => poles_free h
  triples := fun _ _ _ hij hjk hik => no_triple hij hjk hik

theorem five_on_first_traversal :
    FirstTraversal ∧ supports = [some 2, some 1, some 0, some 4, some 3] ∧
    (∀ i, dist (supportCentre i) 0 ≤ 2) ∧
    Nat.card (diskGraph supportCentre).ConnectedComponent = 5 ∧
    (Finset.univ.filter fun i => 2 < dist (supportCentre i) added).card = 3 := by
  refine ⟨first_traversal, supports_eq, ?_, support_five_components, support_three_f_edges⟩
  obtain ⟨e, he⟩ := support_reindex
  intro i
  rw [he, dist_zero_right]
  exact (off_norm_lt_two (some (e i))).le

end Lumii.Facet
