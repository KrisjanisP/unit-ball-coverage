import Lumii.Localize.NearMenu
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
Count supports by size, excluding subsets already covered by the query.
For a common radius, any three distinct support labels give a noncollinear triple.
-/

namespace Lumii.Localize.Nearest

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem menu_size (p : ι → E) (r : ι → ℝ) (s : E) (I : Finset ι) :
    (menu p r s I).ncard ≤ 1 + ∑ k ∈ Finset.range (Module.finrank ℝ E + 1),
      (I.card.choose k - (I.filter (fun i => dist s (p i) ≤ r i)).card.choose k) := by
  classical
  let hit := I.filter fun i => dist s (p i) ≤ r i
  let candidates (k : ℕ) := I.powersetCard k \ hit.powersetCard k
  let points (J : Finset ι) := {x | Support p r s x J}
  let layer (k : ℕ) := ⋃ J ∈ candidates k, points J
  let sizes := Finset.range (Module.finrank ℝ E + 1)
  have hm : menu p r s I = insert s (⋃ k ∈ sizes, layer k) := by
    ext x
    rw [Set.mem_insert_iff, Set.mem_iUnion₂]
    constructor
    · rintro (h | ⟨J, hJ, hs⟩)
      · exact Or.inl h
      obtain ⟨i, hi, hmiss⟩ := hs.2.2.2.2.1
      refine Or.inr ⟨J.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hs.2.1),
        Set.mem_iUnion₂.mpr ⟨J, Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨hJ, rfl⟩, ?_⟩, hs⟩⟩
      intro h
      exact hmiss.not_ge (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp h).1 hi)).2
    · rintro (h | ⟨k, _, hx⟩)
      · exact Or.inl h
      obtain ⟨J, hJ, hs⟩ := Set.mem_iUnion₂.mp hx
      exact Or.inr ⟨J, (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hJ).1).1, hs⟩
  rw [hm, Nat.add_comm 1]
  apply (Set.ncard_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (sizes.set_ncard_biUnion_le layer).trans
  refine Finset.sum_le_sum fun k _ => ?_
  have hsub : hit ⊆ I := Finset.filter_subset _ _
  calc
    (layer k).ncard ≤ ∑ J ∈ candidates k, (points J).ncard :=
      (candidates k).set_ncard_biUnion_le points
    _ ≤ ∑ _J ∈ candidates k, 1 := by
      refine Finset.sum_le_sum fun J _ => ?_
      have hu : (points J).Subsingleton := fun _ hx _ hy => Support.unique hx hy
      exact (Set.ncard_le_one hu.finite).mpr hu
    _ = (candidates k).card := by simp
    _ = I.card.choose k - hit.card.choose k := by
      unfold candidates
      rw [Finset.card_sdiff_of_subset (Finset.powersetCard_mono hsub),
        Finset.card_powersetCard, Finset.card_powersetCard]

theorem Support.affineIndependent_triple {p : ι → E} {ρ : ℝ} {s x : E} {J : Finset ι}
    (hs : Support p (fun _ => ρ) s x J) {i j k : ι}
    (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    AffineIndependent ℝ ![p i, p j, p k] := by
  obtain ⟨_, _, hinj, htight, _, _⟩ := hs
  have hc : EuclideanGeometry.Cospherical (p '' (↑J : Set ι)) := by
    refine ⟨x, ρ, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (dist_comm _ _).trans (htight a ha)
  exact hc.affineIndependent_of_mem_of_ne ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ ⟨k, hk, rfl⟩
    (hinj.ne hi hj hij) (hinj.ne hi hk hik) (hinj.ne hj hk hjk)

end Lumii.Localize.Nearest
