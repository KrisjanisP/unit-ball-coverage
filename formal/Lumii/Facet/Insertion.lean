import Lumii.Facet.Vertices
import Lumii.Facet.Chords

/-! The part of the old face traversed between the two insertion anchors. -/

namespace Lumii.Facet

open Lumii.SphereChart

/-- Intersections of the added circle with any old circle. -/
def anchors : Set Plane :=
  {x | dist x added = 1 ∧ (‖x‖ = 1 ∨ ∃ i : Fin 5, dist x (peripheral i) = 1)}

theorem anchor_mem (b : Bool) : anchor b ∈ anchors :=
  ⟨(anchor_spec b).2, .inl (anchor_spec b).1⟩

private theorem peripheral_norm_sq_gt_two (i : Fin 5) : 2 < ‖peripheral i‖ ^ 2 :=
  off_norm_sq_gt_two (some i)

theorem old_face : region peripheral = connectedComponentIn (complement peripheral) 0 :=
  region_eq_connectedComponentIn peripheral_norm_sq_gt_two

theorem new_face : region off = connectedComponentIn (complement off) 0 :=
  region_eq_connectedComponentIn off_norm_sq_gt_two

/-- Away from the added closed disk, insertion leaves the old frontier unchanged. -/
theorem old_face_walk :
    walk '' Set.Ioo (-span) span = {x | x ∈ frontier (region peripheral) ∧ 1 < dist x added} := by
  rw [walk_image_open]
  ext x
  simp only [Set.mem_ofPred_eq, boundary, mem_frontier_iff off_norm_sq_gt_two,
    mem_frontier_iff peripheral_norm_sq_gt_two]
  constructor
  · rintro ⟨⟨hc, hn⟩, hd⟩
    refine ⟨⟨⟨hc.1, fun i => hc.2 (some i)⟩, ?_⟩, hd⟩
    intro hr
    apply hn
    refine ⟨hr.1, ?_⟩
    rintro (_ | i)
    · exact hd
    · exact hr.2 i
  · rintro ⟨⟨hc, hn⟩, hd⟩
    refine ⟨⟨⟨hc.1, ?_⟩, fun hr => hn ⟨hr.1, fun i => hr.2 (some i)⟩⟩, hd⟩
    rintro (_ | i)
    · exact hd.le
    · exact hc.2 i

private theorem anchor_old_mem (b : Bool) : anchor b ∈ frontier (region peripheral) := by
  obtain ⟨hn, hd, _⟩ := anchor_old b
  exact (mem_frontier_iff peripheral_norm_sq_gt_two).mpr
    ⟨⟨hn.le, fun i => (hd i).le⟩, fun h => h.1.ne hn⟩

theorem old_walk_mem : ∀ s ∈ walkRange, walk s ∈ frontier (region peripheral) := by
  intro s hs
  rcases hs.1.eq_or_lt with h | h
  · rw [← h, walk_start]
    exact anchor_old_mem true
  rcases hs.2.eq_or_lt with h' | h'
  · rw [h', walk_finish]
    exact anchor_old_mem false
  have hw := Set.mem_image_of_mem walk (show s ∈ Set.Ioo (-span) span from ⟨h, h'⟩)
  rw [old_face_walk] at hw
  exact hw.1

theorem old_anchors : anchors ∩ frontier (region peripheral) = {anchor true, anchor false} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hd, hn | ⟨i, hi⟩⟩, hf⟩
    · exact (anchors_iff x).mp ⟨hn, hd⟩
    · have hn := ((mem_frontier_iff peripheral_norm_sq_gt_two).mp hf).1.1
      exact ((added_cap_separation x hn hd.le i).ne' hi).elim
  · rintro (rfl | rfl)
    · exact ⟨anchor_mem true, anchor_old_mem true⟩
    · exact ⟨anchor_mem false, anchor_old_mem false⟩

/-- There is no anchor strictly between the endpoints of the walk. -/
theorem no_earlier_anchor : ∀ s ∈ Set.Ioo (-span) span, walk s ∉ anchors := by
  intro s hs ha
  have hw := Set.mem_image_of_mem walk hs
  rw [old_face_walk] at hw
  exact hw.2.ne' ha.1

/-- Both inward contractions lie in the old face and strictly to the right of the chord. -/
theorem old_right {s t : ℝ} (hs : s ∈ walkRange) (ht : t ∈ walkRange)
    (hst : s < t) (hnear : t < s + 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    (r • walk s ∈ region peripheral ∧ det2 (walk t - walk s) (r • walk s - walk s) < 0) ∧
    (r • walk t ∈ region peripheral ∧ det2 (walk t - walk s) (r • walk t - walk s) < 0) := by
  have h := right_walk.short_chord hst hnear hr hr'
  have hin (u : ℝ) (hu : u ∈ walkRange) : r • walk u ∈ region peripheral :=
    smul_mem_region peripheral_norm_sq_gt_two
      ((mem_frontier_iff peripheral_norm_sq_gt_two).mp (old_walk_mem u hu)).1 hr hr'
  exact ⟨⟨hin s hs, h.1.2⟩, ⟨hin t ht, h.2.2⟩⟩

theorem old_bounded : ∀ s ∈ walkRange, dist (walk (-span)) (walk s) < 2 := by
  intro s _
  rw [walk_start]
  exact walk_bounded true s

end Lumii.Facet
