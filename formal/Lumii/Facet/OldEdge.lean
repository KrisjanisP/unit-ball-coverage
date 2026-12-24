import Lumii.Facet.Insertion

/-! The two insertion anchors lie on the same vertex-free edge of the old face. -/

namespace Lumii.Facet

open Lumii.SphereChart

/-- Poles and pairwise rim intersections of the central and peripheral circles,
before the added circle is inserted. -/
def OldVertex (x : Plane) : Prop :=
  x = pt 0 1 ∨ x = pt 0 (-1) ∨
  (∃ i, x = peripheral i + pt 0 1 ∨ x = peripheral i + pt 0 (-1)) ∨
  (‖x‖ = 1 ∧ ∃ i, dist x (peripheral i) = 1) ∨
  ∃ i j, i ≠ j ∧ dist x (peripheral i) = 1 ∧ dist x (peripheral j) = 1

/-- The closed arc of the central rim cut off by the added disk. -/
theorem old_arc_image :
    (fun s => -ray s) '' baseRange = {x | ‖x‖ = 1 ∧ dist x added ≤ 1} := by
  rw [baseRange, base_image]
  ext x
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hn => (added_iff hn).symm

theorem old_arc_subset :
    (fun s => -ray s) '' baseRange ⊆
      {x | x ∈ frontier (region peripheral) ∧ ‖x‖ = 1 ∧ ¬OldVertex x} := by
  rw [old_arc_image]
  rintro x ⟨hn, ha⟩
  have hd := added_cap_separation x hn.le ha
  have hf : x ∈ frontier (region peripheral) :=
    (mem_frontier_iff (fun i => off_norm_sq_gt_two (some i))).mpr
      ⟨⟨hn.le, fun i => (hd i).le⟩, fun h => h.1.ne hn⟩
  refine ⟨hf, hn, ?_⟩
  have hleft := (added_iff hn).mp ha
  rintro (h | h | ⟨i, h | h⟩ | ⟨_, i, h⟩ | ⟨i, _, _, h, _⟩)
  · norm_num [h] at hleft
  · norm_num [h] at hleft
  · exact (off_poles_outside (some i)).1.not_ge (h ▸ hn.le)
  · exact (off_poles_outside (some i)).2.not_ge (h ▸ hn.le)
  · exact (hd i).ne' h
  · exact (hd i).ne' h

theorem old_arc_preconnected : IsPreconnected ((fun s => -ray s) '' baseRange) :=
  isPreconnected_Icc.image _ continuous_ray.neg.continuousOn

theorem anchor_mem_old_arc (b : Bool) : anchor b ∈ (fun s => -ray s) '' baseRange := by
  rw [old_arc_image]
  exact ⟨(anchor_spec b).1, (anchor_spec b).2.le⟩

/-- The anchors lie on the same connected component of the old central rim
with the old vertices removed. -/
theorem anchors_same_old_edge :
    anchor false ∈ connectedComponentIn
      {x | x ∈ frontier (region peripheral) ∧ ‖x‖ = 1 ∧ ¬OldVertex x} (anchor true) :=
  (old_arc_preconnected.subset_connectedComponentIn (anchor_mem_old_arc true) old_arc_subset)
    (anchor_mem_old_arc false)

end Lumii.Facet
