import Lumii.Localize.NearSupport
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
For a fixed query point, keep that point and the nearest points determined
by small tight supports with distinct sites. This finite set contains the
nearest point of the full lens whenever the lens is nonempty.
-/

namespace Lumii.Localize.Nearest

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Support (p : ι → E) (r : ι → ℝ) (s x : E) (J : Finset ι) : Prop :=
  J.Nonempty ∧ J.card ≤ Module.finrank ℝ E ∧ Set.InjOn p (↑J : Set ι) ∧
    (∀ j ∈ J, dist x (p j) = r j) ∧ (∃ j ∈ J, r j < dist s (p j)) ∧
    Closest s x (lens p r J)

def menu (p : ι → E) (r : ι → ℝ) (s : E) (I : Finset ι) : Set E :=
  {x | x = s ∨ ∃ J ⊆ I, Support p r s x J}

variable {p : ι → E} {r : ι → ℝ} {I J : Finset ι} {s t x y : E}

theorem Support.unique (hx : Support p r s x J) (hy : Support p r s y J) : x = y := by
  obtain ⟨_, _, _, _, _, hcx⟩ := hx
  obtain ⟨_, _, _, _, _, hcy⟩ := hy
  rcases le_total (dist s x) (dist s y) with h | h
  · exact hcy.2 x hcx.1 h
  · exact (hcx.2 y hcy.1 h).symm

theorem menu_finite (p : ι → E) (r : ι → ℝ) (s : E) (I : Finset ι) :
    (menu p r s I).Finite := by
  have hm : menu p r s I = insert s (⋃ J ∈ I.powerset, {x | Support p r s x J}) := by
    ext x
    simp only [menu, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_iUnion₂,
      Finset.mem_powerset, exists_prop]
  rw [hm]
  apply Set.Finite.insert
  apply I.powerset.finite_toSet.biUnion
  intro J _
  exact Set.Subsingleton.finite fun _ hx _ hy => Support.unique hx hy

-- Coincident sites can have different radii in the input, but not among
-- constraints tight at the same point.
private theorem distinct_support (hcard : J.card ≤ Module.finrank ℝ E)
    (htight : ∀ j ∈ J, dist x (p j) = r j) (hout : ∃ j ∈ J, r j < dist s (p j))
    (hc : Closest s x (lens p r J)) : ∃ K ⊆ J, Support p r s x K := by
  classical
  have hsurj : Set.SurjOn p (↑J : Set ι) (↑(J.image p) : Set E) := by
    rw [Finset.coe_image]
    exact Set.surjOn_image _ _
  obtain ⟨K, hK, hinj, himage⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hsurj
  change K ⊆ J at hK
  have rep (j : ι) (hj : j ∈ J) : ∃ k ∈ K, p k = p j ∧ r k = r j := by
    have hmem : p j ∈ K.image p := himage.symm ▸ Finset.mem_image_of_mem p hj
    obtain ⟨k, hk, hp⟩ := Finset.mem_image.mp hmem
    refine ⟨k, hk, hp, ?_⟩
    rw [← htight k (hK hk), hp, htight j hj]
  have hlens : lens p r K = lens p r J := by
    refine Set.Subset.antisymm ?_ (fun _ hy k hk => hy k (hK hk))
    intro y hy j hj
    obtain ⟨k, hk, hp, hr⟩ := rep j hj
    rw [← hp, ← hr]
    exact hy k hk
  obtain ⟨j, hj, hmiss⟩ := hout
  obtain ⟨k, hk, hp, hr⟩ := rep j hj
  refine ⟨K, hK, ⟨k, hk⟩, (Finset.card_le_card hK).trans hcard, hinj,
    fun i hi => htight i (hK hi), ⟨k, hk, ?_⟩, ?_⟩
  · rwa [hp, hr]
  · rwa [hlens]

variable [FiniteDimensional ℝ E]

theorem menu_dominates (ht : t ∈ lens p r I) :
    ∃ x ∈ menu p r s I, Closest s x (lens p r I) := by
  have hclosed : IsClosed (lens p r I) := by
    simp only [lens, Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => Metric.isClosed_closedBall
  obtain ⟨x, hx, hdist⟩ := hclosed.exists_infDist_eq_dist ⟨t, ht⟩ s
  by_cases hs : s = x
  · subst x
    refine ⟨s, Or.inl rfl, hx, ?_⟩
    intro y _ hle
    rw [dist_self] at hle
    exact (dist_le_zero.mp hle).symm
  have hmin : ∀ y ∈ lens p r I, dist s x ≤ dist s y := fun _ hy =>
    hdist.symm.le.trans (Metric.infDist_le_dist_of_mem hy)
  obtain ⟨J, hJ, _, hcard, htight, hout, hc⟩ := exists_near_support hx hs hmin
  obtain ⟨K, hK, hsupport⟩ := distinct_support hcard htight hout hc
  exact ⟨x, Or.inr ⟨K, hK.trans hJ, hsupport⟩, hx,
    fun y hy => hc.2 y (fun j hj => hy j (hJ hj))⟩

end Lumii.Localize.Nearest
