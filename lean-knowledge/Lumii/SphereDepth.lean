import Lumii.CapClassification
import Lumii.StereographicCaps
import Mathlib.Data.Finset.Max

/-!
Correctness of the sphere-to-plane depth reduction. The planar solver's
contract concerns only regular disk and exterior labels. Every candidate
is rescored against the original closed caps, including singleton labels.
-/

open scoped InnerProductSpace
open Lumii.SphereChart

namespace Lumii.SphereDepth

variable {ι : Type*} [Fintype ι]

noncomputable def capLabels (a : ι → Space) (b : ι → ℝ) (u : Space) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => b i ≤ ⟪a i, u⟫_ℝ

/-- Count each regular input label separately, even if two planar circles coincide. -/
noncomputable def planarLabels (a : ι → Space) (b : ι → ℝ) (x : Plane) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => |b i| < ‖a i‖ ∧ side (a i) (b i) x

private noncomputable def fullLabels (a : ι → Space) (b : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => b i ≤ -‖a i‖

/-- If there are no regular caps, the pole suffices as the ordinary candidate. -/
noncomputable def regularWitness (a : ι → Space) (b : ι → ℝ) (x : Plane) : Space := by
  classical
  exact if ∃ i, |b i| < ‖a i‖ then lift x else north

noncomputable def candidates (a : ι → Space) (b : ι → ℝ) (x : Plane) : Finset Space := by
  classical
  exact insert north (insert (regularWitness a b x)
    ((Finset.univ.filter fun i => a i ≠ 0 ∧ b i = ‖a i‖).image fun i => tip (a i)))

private theorem witness_unit (a : ι → Space) (b : ι → ℝ) (x : Plane) :
    ‖regularWitness a b x‖ = 1 := by
  classical
  by_cases h : ∃ i, |b i| < ‖a i‖ <;> simp [regularWitness, h, norm_north, norm_lift]

private theorem candidate_unit {a : ι → Space} {b : ι → ℝ} {x : Plane} {c : Space}
    (hc : c ∈ candidates a b x) : ‖c‖ = 1 := by
  classical
  simp only [candidates, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hc
  rcases hc with rfl | rfl | ⟨i, ⟨ha, _⟩, rfl⟩
  · exact norm_north
  · exact witness_unit _ _ _
  · exact norm_tip ha

private theorem disjoint_full_planar (a : ι → Space) (b : ι → ℝ) (x : Plane) :
    Disjoint (fullLabels a b) (planarLabels a b x) := by
  classical
  refine Finset.disjoint_left.mpr fun i hi hj => ?_
  exact (not_lt_of_ge (Finset.mem_filter.mp hi).2)
    (abs_lt.mp (Finset.mem_filter.mp hj).2.1).1

/-- The lifted planar depth plus the number of full caps is only a lower bound
on its original score: the lift can also land on a singleton. -/
private theorem covered_at_witness [DecidableEq ι] (a : ι → Space) (b : ι → ℝ) (x : Plane)
    (hoff : ∀ i, |b i| < ‖a i‖ → (a i) 2 ≠ b i) :
    fullLabels a b ∪ planarLabels a b x ⊆ capLabels a b (regularWitness a b x) := by
  classical
  intro i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases Finset.mem_union.mp hi with hf | hr
  · exact (cap_iff_cases _ _ (witness_unit a b x)).mpr (Or.inl (Finset.mem_filter.mp hf).2)
  · obtain ⟨hreg, hside⟩ := (Finset.mem_filter.mp hr).2
    have h : ∃ j, |b j| < ‖a j‖ := ⟨i, hreg⟩
    simpa [regularWitness, h] using
      (cap_lift_iff_side (a i) (b i) (hoff i hreg) x).mpr hside

/-- For an admissible north chart, any fully rescored best candidate is a
global winner. No planar answer is required when there are no regular caps. -/
theorem optimal_of_planar_winner (a : ι → Space) (b : ι → ℝ)
    (hoff : ∀ i, |b i| < ‖a i‖ → (a i) 2 ≠ b i) (x : Plane)
    (hplan : (∃ i, |b i| < ‖a i‖) →
      ∀ y, (planarLabels a b y).card ≤ (planarLabels a b x).card)
    {c : Space} (hc : c ∈ candidates a b x)
    (hbest : ∀ v ∈ candidates a b x, (capLabels a b v).card ≤ (capLabels a b c).card) :
    ‖c‖ = 1 ∧ ∀ u, ‖u‖ = 1 → (capLabels a b u).card ≤ (capLabels a b c).card := by
  classical
  refine ⟨candidate_unit hc, fun u hu => ?_⟩
  by_cases hm : u ∈ candidates a b x
  · exact hbest u hm
  have hnu : u ≠ north := fun h => hm (by simp [h, candidates])
  have covered : capLabels a b u ⊆ fullLabels a b ∪ planarLabels a b (project u) := by
    intro i hi
    rcases (cap_iff_cases _ _ hu).mp (Finset.mem_filter.mp hi).2 with hf | ⟨hr, hi⟩ | ⟨ha, hb, ht⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr,
        (cap_lift_iff_side _ _ (hoff i hr) _).mp (by simpa [lift_project hu hnu] using hi)⟩
    · exfalso
      apply hm
      simp only [candidates, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact Or.inr (Or.inr ⟨i, ⟨ha, hb⟩, ht.symm⟩)
  have hxy : (planarLabels a b (project u)).card ≤ (planarLabels a b x).card := by
    by_cases hreg : ∃ i, |b i| < ‖a i‖
    · exact hplan hreg _
    · have hz : planarLabels a b (project u) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun i hi => hreg ⟨i, (Finset.mem_filter.mp hi).2.1⟩
      simp [hz]
  calc
    _ ≤ _ := Finset.card_le_card covered
    _ = _ := Finset.card_union_of_disjoint (disjoint_full_planar _ _ _)
    _ ≤ _ := Nat.add_le_add_left hxy (fullLabels a b).card
    _ = _ := (Finset.card_union_of_disjoint (disjoint_full_planar a b x)).symm
    _ ≤ _ := Finset.card_le_card (covered_at_witness a b x hoff)
    _ ≤ _ := hbest (regularWitness a b x) (by simp [candidates])

/-- Changing orthonormal coordinates preserves the actual covered index set. -/
theorem labels_in_frame (e : Space ≃ₗᵢ[ℝ] Space) (a : ι → Space) (b : ι → ℝ)
    (u : Space) : capLabels (fun i => e (a i)) b (e u) = capLabels a b u := by
  classical
  ext i
  simp [capLabels, e.inner_map_map]

private theorem exists_best (a : ι → Space) (b : ι → ℝ) (x : Plane) :
    ∃ c ∈ candidates a b x, ∀ v ∈ candidates a b x,
      (capLabels a b v).card ≤ (capLabels a b c).card := by
  classical
  exact (candidates a b x).exists_max_image (fun v => (capLabels a b v).card)
    ⟨north, by simp [candidates]⟩

/-- Rescore the finite candidate set using the original spherical inequalities. -/
noncomputable def bestCandidate (a : ι → Space) (b : ι → ℝ) (x : Plane) : Space :=
  (exists_best a b x).choose

/-- Undo the change of coordinates: both the witness and its covered labels
refer to the given sphere, not to a replacement instance. -/
theorem best_in_frame (a : ι → Space) (b : ι → ℝ) (e : Space ≃ₗᵢ[ℝ] Space)
    (hoff : ∀ i, |b i| < ‖a i‖ → (e (a i)) 2 ≠ b i) (x : Plane)
    (hplan : (∃ i, |b i| < ‖e (a i)‖) → ∀ y,
      (planarLabels (e ∘ a) b y).card ≤ (planarLabels (e ∘ a) b x).card) :
    let c := bestCandidate (e ∘ a) b x
    ‖e.symm c‖ = 1 ∧ (∀ v, ‖v‖ = 1 →
      (capLabels a b v).card ≤ (capLabels a b (e.symm c)).card) ∧
      capLabels a b (e.symm c) = capLabels (e ∘ a) b c := by
  let c := bestCandidate (e ∘ a) b x
  have hc := (exists_best (e ∘ a) b x).choose_spec
  obtain ⟨hunit, hmax⟩ := optimal_of_planar_winner (e ∘ a) b
    (fun i hi => hoff i (by simpa using hi)) x hplan hc.1 hc.2
  have hlabels : capLabels a b (e.symm c) = capLabels (e ∘ a) b c := by
    simpa only [Function.comp_def, e.apply_symm_apply] using (labels_in_frame e a b (e.symm c)).symm
  refine ⟨(e.symm.norm_map c).trans hunit, fun v hv => ?_, hlabels⟩
  rw [hlabels, ← labels_in_frame e a b v]
  exact hmax (e v) ((e.norm_map v).trans hv)

end Lumii.SphereDepth
