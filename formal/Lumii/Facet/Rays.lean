import Lumii.Facet.Face
import Lumii.Facet.Disks

/-! Radial parametrization of the seven-disk face and the circles supporting each ray. -/

namespace Lumii.Facet

open Lumii.SphereChart

noncomputable section

def boundary : Set Plane := frontier (region off)

def unitRim : Set Plane := {u | ‖u‖ = 1}

variable {x u : Plane}

theorem boundary_closed (hx : x ∈ boundary) : x ∈ closedRegion off :=
  ((mem_frontier_iff off_norm_sq_gt_two).mp hx).1

theorem boundary_unit (hx : x ∈ boundary) : ‖radial x‖ = 1 :=
  (radial_bijOn off_norm_sq_gt_two).mapsTo hx

theorem boundary_compact : IsCompact boundary := by
  refine (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset isClosed_frontier ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (boundary_closed hx).1

def liftRay : Plane → Plane := Function.invFunOn radial boundary

theorem liftRay_mem (hu : ‖u‖ = 1) : liftRay u ∈ boundary :=
  (radial_bijOn off_norm_sq_gt_two).surjOn.mapsTo_invFunOn hu

theorem radial_liftRay (hu : ‖u‖ = 1) : radial (liftRay u) = u :=
  (radial_bijOn off_norm_sq_gt_two).invOn_invFunOn.2 hu

theorem liftRay_radial (hx : x ∈ boundary) : liftRay (radial x) = x :=
  (radial_bijOn off_norm_sq_gt_two).invOn_invFunOn.1 hx

def radialHomeomorph : boundary ≃ₜ unitRim := by
  let e : boundary ≃ unitRim :=
    { toFun := fun x => ⟨radial x, boundary_unit x.property⟩
      invFun := fun u => ⟨liftRay u, liftRay_mem u.property⟩
      left_inv := fun x => Subtype.ext (liftRay_radial x.property)
      right_inv := fun u => Subtype.ext (radial_liftRay u.property) }
  haveI : CompactSpace boundary := isCompact_iff_compactSpace.mp boundary_compact
  have he : Continuous e := (continuousOn_radial off_norm_sq_gt_two).mapsToRestrict
    (radial_bijOn off_norm_sq_gt_two).mapsTo
  exact he.homeoOfEquivCompactToT2

theorem radial_homeomorphic :
    IsHomeomorph (fun x : boundary => (⟨radial x, boundary_unit x.property⟩ : unitRim)) :=
  radialHomeomorph.isHomeomorph

theorem continuousOn_liftRay : ContinuousOn liftRay unitRim :=
  continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp radialHomeomorph.continuous_symm)

theorem directions_disjoint (hx : ‖x‖ ≤ 1) {i j : Option (Fin 5)}
    (hi : dist x (off i) ≤ 1) (hj : dist x (off j) ≤ 1) : i = j := by
  cases i <;> cases j
  · rfl
  · exact ((added_cap_separation x hx hi _).not_ge hj).elim
  · exact ((added_cap_separation x hx hj _).not_ge hi).elim
  · rename_i i j
    congr 1
    by_contra h
    apply (peripheral_dist_gt_two h).not_ge
    exact (dist_triangle_left _ _ x).trans ((add_le_add hi hj).trans (by norm_num))

private theorem liftRay_smul (hu : ‖u‖ = 1) : ‖liftRay u‖ • u = liftRay u := by
  have hn := norm_ne_zero_iff.mpr (frontier_ne_zero off_norm_sq_gt_two (liftRay_mem hu))
  calc
    _ = ‖liftRay u‖ • radial (liftRay u) := by rw [radial_liftRay hu]
    _ = liftRay u := smul_inv_smul₀ hn _

theorem liftRay_central (hu : ‖u‖ = 1) :
    ‖liftRay u‖ = 1 ↔ ∀ i, 1 ≤ dist u (off i) := by
  constructor
  · intro hn
    have he := liftRay_smul hu
    rw [hn, one_smul] at he
    rw [he]
    exact (boundary_closed (liftRay_mem hu)).2
  intro h
  have hb : u ∈ boundary :=
    (mem_frontier_iff off_norm_sq_gt_two).mpr ⟨⟨hu.le, h⟩, fun hr => hr.1.ne hu⟩
  have he := liftRay_radial hb
  rw [radial, hu, inv_one, one_smul] at he
  rwa [he]

/-- A ray hits a noncentral circle exactly when its unit endpoint is in that closed cap. -/
theorem liftRay_support (hu : ‖u‖ = 1) (i : Option (Fin 5)) :
    dist (liftRay u) (off i) = 1 ↔ dist u (off i) ≤ 1 := by
  obtain ⟨hc, hout⟩ := (mem_frontier_iff off_norm_sq_gt_two).mp (liftRay_mem hu)
  rcases hc.1.eq_or_lt with hn | hn
  · have he := liftRay_smul hu
    rw [hn, one_smul] at he
    rw [← he]
    exact ⟨fun h => h.le, fun h => le_antisymm h ((liftRay_central hu).mp hn i)⟩
  have hcap (j : Option (Fin 5)) (hj : dist (liftRay u) (off j) = 1) :
      dist u (off j) < 1 := by
    by_contra! h
    have huj : u ∈ closedRegion (fun _ : Unit => off j) := ⟨hu.le, fun _ => h⟩
    have hin := smul_mem_region (fun _ => off_norm_sq_gt_two j) huj (norm_nonneg _) hn
    rw [liftRay_smul hu] at hin
    exact (hin.2 ()).ne' hj
  refine ⟨fun hi => (hcap i hi).le, fun hi => ?_⟩
  have htight : ∃ j, dist (liftRay u) (off j) = 1 := by
    by_contra! h
    exact hout ⟨hn, fun j => (hc.2 j).lt_of_ne (h j).symm⟩
  obtain ⟨j, hj⟩ := htight
  rw [directions_disjoint hu.le hi (hcap j hj).le]
  exact hj

end
end Lumii.Facet
