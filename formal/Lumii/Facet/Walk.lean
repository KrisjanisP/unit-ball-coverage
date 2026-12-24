import Lumii.Facet.Rays
import Lumii.Facet.Chart
import Lumii.Facet.Components

/-! The boundary walk between the anchors and its return along the added circle. -/

namespace Lumii.Facet

open Lumii.SphereChart

noncomputable section

def walk (s : ℝ) : Plane := liftRay (ray s)

def baseWalk (s : ℝ) : Plane := liftRay (-ray s)

def walkRange := Set.Icc (-span) span

def baseRange := Set.Icc (-span⁻¹) span⁻¹

private theorem norm_neg_ray (s : ℝ) : ‖-ray s‖ = 1 := by rw [norm_neg, norm_ray]

theorem continuous_walk : Continuous walk :=
  continuousOn_liftRay.comp_continuous continuous_ray norm_ray

theorem continuous_baseWalk : Continuous baseWalk :=
  continuousOn_liftRay.comp_continuous continuous_ray.neg norm_neg_ray

theorem walk_injective : Function.Injective walk := by
  intro s t h
  apply ray_injective
  simpa only [walk, radial_liftRay (norm_ray _)] using congrArg radial h

theorem baseWalk_injective : Function.Injective baseWalk := by
  intro s t h
  apply ray_injective
  apply neg_injective
  simpa only [baseWalk, radial_liftRay (norm_neg_ray _)] using congrArg radial h

theorem walk_mem (s : ℝ) : walk s ∈ boundary := liftRay_mem (norm_ray s)

theorem baseWalk_mem (s : ℝ) : baseWalk s ∈ boundary := liftRay_mem (norm_neg_ray s)

theorem walk_bounded (b : Bool) (s : ℝ) : dist (anchor b) (walk s) < 2 :=
  strict_bounded (anchor_spec b).1 (anchor_spec b).2 (boundary_closed (walk_mem s))

private theorem liftRay_anchor (b : Bool) : liftRay (anchor b) = anchor b := by
  obtain ⟨hn, hd⟩ := anchor_spec b
  have hb : anchor b ∈ boundary := by
    refine (mem_frontier_iff off_norm_sq_gt_two).mpr ⟨⟨hn.le, ?_⟩, fun h => h.1.ne hn⟩
    rintro (_ | i)
    · exact hd.ge
    · exact (added_cap_separation _ hn.le hd.le i).le
  simpa only [radial, hn, inv_one, one_smul] using liftRay_radial hb

theorem walk_start : walk (-span) = anchor true := by
  rw [walk, ray_start, liftRay_anchor]

theorem walk_finish : walk span = anchor false := by
  rw [walk, ray_finish, liftRay_anchor]

theorem baseWalk_start : baseWalk (-span⁻¹) = anchor false := by
  rw [baseWalk, base_start, liftRay_anchor]

theorem baseWalk_finish : baseWalk span⁻¹ = anchor true := by
  rw [baseWalk, base_finish, liftRay_anchor]

theorem baseWalk_endpoints : ‖baseWalk (-span⁻¹)‖ = 1 ∧ ‖baseWalk span⁻¹‖ = 1 := by
  rw [baseWalk_start, baseWalk_finish]
  exact ⟨(anchor_spec false).1, (anchor_spec true).1⟩

private theorem liftRay_image_iff {p : Plane → Prop} {x : Plane} :
    x ∈ liftRay '' {u | ‖u‖ = 1 ∧ p u} ↔ x ∈ boundary ∧ p (radial x) := by
  constructor
  · rintro ⟨u, ⟨hu, hp⟩, rfl⟩
    exact ⟨liftRay_mem hu, by rwa [radial_liftRay hu]⟩
  · rintro ⟨hx, hp⟩
    exact ⟨radial x, ⟨boundary_unit hx, hp⟩, liftRay_radial hx⟩

theorem walk_union_baseWalk : walk '' walkRange ∪ baseWalk '' baseRange = boundary := by
  unfold walk baseWalk
  rw [← Set.image_image liftRay ray, ← Set.image_image liftRay (fun s => -ray s),
    walkRange, baseRange, ray_image, base_image]
  ext x
  rw [Set.mem_union, liftRay_image_iff, liftRay_image_iff, ← and_or_left]
  exact and_iff_left (le_total _ _)

private theorem boundary_added_iff {x : Plane} (hx : x ∈ boundary) :
    dist x added = 1 ↔ radial x 0 ≤ -399/400 := by
  have h := (liftRay_support (boundary_unit hx) none).trans (added_iff (boundary_unit hx))
  rwa [liftRay_radial hx] at h

theorem baseWalk_image :
    baseWalk '' baseRange = {x | x ∈ boundary ∧ dist x added = 1} := by
  unfold baseWalk
  rw [← Set.image_image liftRay (fun s => -ray s), baseRange, base_image]
  ext x
  rw [liftRay_image_iff, Set.mem_ofPred_eq]
  exact and_congr_right fun hx => (boundary_added_iff hx).symm

theorem walk_image_open :
    walk '' Set.Ioo (-span) span = {x | x ∈ boundary ∧ 1 < dist x added} := by
  unfold walk
  rw [← Set.image_image liftRay ray, ray_image_open]
  ext x
  rw [liftRay_image_iff, Set.mem_ofPred_eq]
  apply and_congr_right
  intro hx
  have hd : 1 ≤ dist x added := (boundary_closed hx).2 none
  rw [← not_le, ← boundary_added_iff hx]
  exact ⟨fun h => hd.lt_of_ne (Ne.symm h), fun h => h.ne'⟩

theorem baseWalk_dist {s : ℝ} (hs : s ∈ baseRange) : dist (baseWalk s) added = 1 := by
  have h := Set.mem_image_of_mem baseWalk hs
  rw [baseWalk_image] at h
  exact h.2

theorem baseWalk_norm_lt {s : ℝ} (hs : s ∈ Set.Ioo (-span⁻¹) span⁻¹) :
    ‖baseWalk s‖ < 1 := by
  refine (boundary_closed (baseWalk_mem s)).1.lt_of_ne ?_
  intro hn
  have ha : baseWalk s = anchor true ∨ baseWalk s = anchor false :=
    (anchors_iff _).mp ⟨hn, baseWalk_dist (Set.Ioo_subset_Icc_self hs)⟩
  rcases ha with h | h
  · exact hs.2.ne (baseWalk_injective (h.trans baseWalk_finish.symm))
  · exact hs.1.ne (baseWalk_injective (baseWalk_start.trans h.symm))

theorem baseWalk_avoids_peripheral {s : ℝ} (hs : s ∈ baseRange) (i : Fin 5) :
    1 < dist (baseWalk s) (peripheral i) :=
  added_cap_separation _ (boundary_closed (baseWalk_mem s)).1 (baseWalk_dist hs).le i

theorem baseWalk_avoids_poles (s : ℝ) (i : Option (Fin 5)) :
    baseWalk s ≠ off i + pt 0 1 ∧ baseWalk s ≠ off i + pt 0 (-1) := by
  have hn := (boundary_closed (baseWalk_mem s)).1
  exact ⟨fun h => (off_poles_outside i).1.not_ge (h ▸ hn),
    fun h => (off_poles_outside i).2.not_ge (h ▸ hn)⟩

end
end Lumii.Facet
