import Lumii.AnchorCoverage
import Lumii.StereographicCaps

/-!
Preserve the closed sides containing a given point. First move to a
boundary in the plane, then to a boundary relative to one circle.
-/

open Set Lumii.SphereChart
namespace Lumii.PlanarCandidates

/-- Each originally satisfied closed side stays satisfied, including both
sides when `x` lies on a rim. -/
def Retains (S : Finset (Plane × ℝ)) (x y : Plane) : Prop :=
  ∀ k ∈ S, (‖x - k.1‖ ^ 2 ≤ k.2 → ‖y - k.1‖ ^ 2 ≤ k.2) ∧
    (k.2 ≤ ‖x - k.1‖ ^ 2 → k.2 ≤ ‖y - k.1‖ ^ 2)

private def sideRegion (x : Plane) (k : Plane × ℝ) : Set Plane :=
  {y | (‖x - k.1‖ ^ 2 ≤ k.2 → ‖y - k.1‖ ^ 2 ≤ k.2) ∧
    (k.2 ≤ ‖x - k.1‖ ^ 2 → k.2 ≤ ‖y - k.1‖ ^ 2)}

private lemma cont (k : Plane × ℝ) : Continuous (fun y : Plane => ‖y - k.1‖ ^ 2) :=
  (continuous_id.sub continuous_const).norm.pow 2

private lemma region_closed (x : Plane) (k : Plane × ℝ) : IsClosed (sideRegion x k) := by
  classical
  by_cases h₁ : ‖x - k.1‖ ^ 2 ≤ k.2 <;> by_cases h₂ : k.2 ≤ ‖x - k.1‖ ^ 2
  · simpa [sideRegion, h₁, h₂, Set.ofPred_and] using
      (isClosed_le (cont k) continuous_const).inter (isClosed_le continuous_const (cont k))
  · simpa [sideRegion, h₁, h₂] using isClosed_le (cont k) continuous_const
  · simpa [sideRegion, h₁, h₂] using isClosed_le continuous_const (cont k)
  · simp [sideRegion, h₁, h₂]

private lemma frontier_on_rim (x : Plane) (k : Plane × ℝ) {u : Plane}
    (hu : u ∈ frontier (sideRegion x k)) : ‖u - k.1‖ ^ 2 = k.2 := by
  have hmem := (region_closed x k).frontier_subset hu
  have hn := (mem_frontier_iff_notMem_interior hmem).mp hu
  by_contra he
  have hint : u ∈ interior (sideRegion x k) := by
    rcases lt_or_gt_of_ne he with hl | hg
    · have hopen : IsOpen {y : Plane | ‖y - k.1‖ ^ 2 < k.2} := isOpen_lt (cont k) continuous_const
      apply mem_interior_iff_mem_nhds.mpr
      apply Filter.mem_of_superset (hopen.mem_nhds hl)
      intro y hy
      change (_ → _) ∧ (_ → _)
      constructor
      · intro _; exact le_of_lt hy
      · intro hx; exact False.elim (not_le_of_gt hl ((hmem.2) hx))
    · have hopen : IsOpen {y : Plane | k.2 < ‖y - k.1‖ ^ 2} := isOpen_lt continuous_const (cont k)
      apply mem_interior_iff_mem_nhds.mpr
      apply Filter.mem_of_superset (hopen.mem_nhds hg)
      intro y hy
      change (_ → _) ∧ (_ → _)
      constructor
      · intro hx; exact False.elim (not_le_of_gt hg ((hmem.1) hx))
      · intro _; exact le_of_lt hy
  exact hn hint

/-- An arbitrary marked point on each rim suffices together with the origin
and points on pairs of distinct rims. -/
theorem exists_feature_retaining (S : Finset (Plane × ℝ))
    (hpos : ∀ k ∈ S, 0 < k.2) (mark : (Plane × ℝ) → Plane)
    (hmark : ∀ k ∈ S, ‖mark k - k.1‖ ^ 2 = k.2) (x : Plane) :
    ∃ y, Retains S x y ∧ (y = 0 ∨ (∃ k ∈ S, y = mark k) ∨
      ∃ k ∈ S, ∃ l ∈ S, k ≠ l ∧ ‖y - k.1‖ ^ 2 = k.2 ∧ ‖y - l.1‖ ^ 2 = l.2) := by
  classical
  let K : Set Plane := ⋂ k ∈ S, sideRegion x k
  have hret (y : Plane) : y ∈ K ↔ Retains S x y := by simp [K, Retains, sideRegion]
  have hx : x ∈ K := hret x |>.2 (by intro k hk; exact ⟨id, id⟩)
  by_cases hzero : (0 : Plane) ∈ K
  · exact ⟨0, (hret 0).1 hzero, Or.inl rfl⟩
  have hp : K ≠ univ := by intro he; apply hzero; rw [he]; trivial
  obtain ⟨u, hu, k, hk, huk⟩ := Lumii.exists_frontier_member_of_closed_inter S (sideRegion x)
    (fun k _ => region_closed x k) ⟨x, hx⟩ hp
  have heq : ‖u - k.1‖ ^ 2 = k.2 := frontier_on_rim x k huk
  by_cases hm : mark k ∈ K
  · exact ⟨mark k, (hret _).1 hm, Or.inr (Or.inl ⟨k, hk, rfl⟩)⟩
  let C : Set Plane := Metric.sphere k.1 (Real.sqrt k.2)
  have eq_iff (y : Plane) : y ∈ C ↔ ‖y - k.1‖ ^ 2 = k.2 := by
    rw [Metric.mem_sphere, dist_eq_norm]
    have hs := Real.sq_sqrt (le_of_lt (hpos k hk))
    constructor
    · intro h; rw [h, hs]
    · intro h; nlinarith [norm_nonneg (y - k.1), Real.sqrt_nonneg k.2]
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num [finrank_euclideanSpace_fin])
      k.1 (Real.sqrt k.2))
  let B (j : Plane × ℝ) : Set C := Subtype.val ⁻¹' sideRegion x j
  have hc : ∀ j ∈ S.erase k, IsClosed (B j) :=
    fun j _ => (region_closed x j).preimage continuous_subtype_val
  let v : C := ⟨u, (eq_iff u).2 heq⟩
  have hv : v ∈ ⋂ j ∈ S.erase k, B j := by
    refine mem_iInter₂.mpr fun j hj => ?_
    exact mem_iInter₂.mp hu j (Finset.mem_of_mem_erase hj)
  let m : C := ⟨mark k, (eq_iff _).2 (hmark k hk)⟩
  have hm' : m ∉ ⋂ j ∈ S.erase k, B j := by
    intro h
    apply hm
    apply mem_iInter₂.mpr
    intro j hj
    by_cases hjk : j = k
    · subst j
      change (_ → _) ∧ (_ → _)
      rw [hmark k hk]
      exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
    · exact mem_iInter₂.mp h j (Finset.mem_erase.mpr ⟨hjk, hj⟩)
  have hp' : (⋂ j ∈ S.erase k, B j) ≠ univ := by intro h; apply hm'; rw [h]; trivial
  obtain ⟨w, hw, j, hj, hwj⟩ := Lumii.exists_frontier_member_of_closed_inter
    (S.erase k) B hc ⟨v, hv⟩ hp'
  have hfront : (w : Plane) ∈ frontier (sideRegion x j) :=
    continuous_subtype_val.frontier_preimage_subset (sideRegion x j) hwj
  refine ⟨w, ?_, Or.inr (Or.inr ⟨k, hk, j, Finset.mem_of_mem_erase hj,
    (Finset.mem_erase.mp hj).1.symm, (eq_iff w).1 w.property, frontier_on_rim x j hfront⟩)⟩
  apply (hret _).1
  apply mem_iInter₂.mpr
  intro i hi
  by_cases hik : i = k
  · subst i
    change (_ → _) ∧ (_ → _)
    rw [(eq_iff w).1 w.property]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · exact mem_iInter₂.mp hw i (Finset.mem_erase.mpr ⟨hik, hi⟩)

end Lumii.PlanarCandidates
