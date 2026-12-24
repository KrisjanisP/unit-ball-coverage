import Lumii.Reduction.Frontier

/-!
Preserve all hits while moving to a boundary within a preconnected set.
For signed ball tests, restrict the move to points no farther from `z` than `x`.
-/

open Lumii.Reduction

namespace Lumii.Localize.Profile

private theorem relative_frontier {E : Type} [TopologicalSpace E] {X A : Set E} {y : X}
    (hy : y ∈ frontier ((Subtype.val : X → E) ⁻¹' A)) :
    (∃ u ∈ X, u ∉ A) ∧ (y : E) ∈ frontier A := by
  refine ⟨?_, continuous_subtype_val.frontier_preimage_subset A hy⟩
  by_contra h
  have hall : (Subtype.val : X → E) ⁻¹' A = Set.univ := by
    refine Set.eq_univ_of_forall fun u => ?_
    exact Classical.byContradiction fun hu => h ⟨u, u.property, hu⟩
  rw [hall, frontier_univ] at hy
  exact Set.notMem_empty _ hy

theorem to_boundary {E ι : Type} [TopologicalSpace E] [Fintype ι]
    (X : Set E) (hc : IsPreconnected X) (A : ι → Set E) (hclosed : ∀ i, IsClosed (A i))
    (x z : E) (hx : x ∈ X) (hz : z ∈ X) :
    (∀ i, x ∈ A i → z ∈ A i) ∨ ∃ (i : ι) (y : E), y ∈ X ∧
      (∃ u ∈ X, u ∉ A i) ∧ y ∈ frontier (A i) ∧ (∀ j, x ∈ A j → y ∈ A j) := by
  classical
  by_cases h : ∀ i, x ∈ A i → z ∈ A i
  · exact Or.inl h
  right
  have : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp hc
  let s := Finset.univ.filter fun i => x ∈ A i
  let B (i : ι) : Set X := Subtype.val ⁻¹' A i
  have hmem : (⟨x, hx⟩ : X) ∈ ⋂ i ∈ s, B i :=
    Set.mem_iInter₂.mpr fun _ hi => (Finset.mem_filter.mp hi).2
  have keep (u : X) (hu : u ∈ ⋂ i ∈ s, B i) : ∀ j, x ∈ A j → (u : E) ∈ A j :=
    fun j hj => Set.mem_iInter₂.mp hu j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hproper : (⋂ i ∈ s, B i) ≠ Set.univ := by
    intro heq
    exact h (keep ⟨z, hz⟩ (heq ▸ Set.mem_univ _))
  obtain ⟨y, hy, i, _, hfront⟩ := Lumii.exists_frontier_member_of_closed_inter s B
    (fun i _ => (hclosed i).preimage continuous_subtype_val) ⟨_, hmem⟩ hproper
  obtain ⟨hmiss, hboundary⟩ := relative_frontier hfront
  exact ⟨i, y, y.property, hmiss, hboundary, keep y hy⟩

private theorem ball_test {E : Type} [MetricSpace E] (p : E) (r : ℝ) (s : Bool) :
    IsClosed {u | ballHit p r s u} ∧
      frontier {u | ballHit p r s u} ⊆ {u | dist u p = r} := by
  have hc : Continuous (fun u => dist u p) := continuous_id.dist continuous_const
  cases s <;> simp only [ballHit, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨isClosed_le continuous_const hc,
      fun _ hu => Eq.symm (frontier_le_subset_eq continuous_const hc hu)⟩
  · exact ⟨isClosed_le hc continuous_const, frontier_le_subset_eq hc continuous_const⟩

theorem ball_boundary {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (p : ι → E) (r : ι → ℝ) (s : ι → Bool) (x z : E) :
    (∀ i, ballHit (p i) (r i) (s i) x → ballHit (p i) (r i) (s i) z) ∨
      ∃ (i : ι) (y : E), dist y z ≤ dist x z ∧ dist y (p i) = r i ∧
        (∀ j, ballHit (p j) (r j) (s j) x → ballHit (p j) (r j) (s j) y) := by
  rcases to_boundary (Metric.closedBall z (dist x z)) (convex_closedBall _ _).isPreconnected
      (fun i => {u | ballHit (p i) (r i) (s i) u}) (fun i => (ball_test _ _ _).1) x z
      (Metric.mem_closedBall.mpr le_rfl) (Metric.mem_closedBall_self dist_nonneg) with
    h | ⟨i, y, hy, _, hf, hkeep⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, y, Metric.mem_closedBall.mp hy, (ball_test _ _ _).2 hf, hkeep⟩

end Lumii.Localize.Profile
