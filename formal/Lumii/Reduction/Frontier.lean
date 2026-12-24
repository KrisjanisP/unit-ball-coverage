import Mathlib
import Lumii.CapTransfer

/-!
Move a point with a strictly better score to the frontier of a closed test
without losing any test it satisfies. For caps the frontier is relative
to the unit sphere.
-/

open scoped InnerProductSpace

namespace Lumii.Reduction

noncomputable section

def caps {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (a : ι → E) (b w : ι → ℝ) (x : E) : ℝ :=
  ∑ i, if b i ≤ ⟪a i, x⟫_ℝ then w i else 0

def ballHit {E : Type} [MetricSpace E] (p : E) (r : ℝ) (s : Bool) (x : E) : Prop :=
  if s then dist x p ≤ r else r ≤ dist x p

def balls {E ι : Type} [MetricSpace E] [Fintype ι]
    (p : ι → E) (r : ι → ℝ) (s : ι → Bool) (w : ι → ℝ) (x : E) : ℝ := by
  classical
  exact ∑ i, if ballHit (p i) (r i) (s i) x then w i else 0

theorem balls_interior_eq {E ι : Type} [NormedAddCommGroup E] [Fintype ι]
    (p : ι → E) (r w : ι → ℝ) (x : E) :
    balls p r (fun _ => true) w x = BallSections.ballWeight p r w x := by
  classical
  simp [balls, ballHit, BallSections.ballWeight, Finset.sum_filter]

private theorem weighted_frontier {X ι : Type} [TopologicalSpace X] [PreconnectedSpace X]
    [Fintype ι] (hit : ι → X → Prop) [∀ i y, Decidable (hit i y)]
    (hclosed : ∀ i, IsClosed {y | hit i y}) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {x z : X} (hlt : (∑ i, if hit i z then w i else 0) < ∑ i, if hit i x then w i else 0) :
    ∃ (i : ι) (y : X), y ∈ frontier {u | hit i u} ∧
      (∑ j, if hit j x then w j else 0) ≤ ∑ j, if hit j y then w j else 0 := by
  let s := Finset.univ.filter fun i => hit i x
  let A (i : ι) : Set X := {y | hit i y}
  have hx : x ∈ ⋂ i ∈ s, A i :=
    Set.mem_iInter₂.mpr fun _ hi => (Finset.mem_filter.mp hi).2
  have hle (y : X) (hy : y ∈ ⋂ i ∈ s, A i) :
      (∑ i, if hit i x then w i else 0) ≤ ∑ i, if hit i y then w i else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : hit i x
    · have hyi : hit i y := Set.mem_iInter₂.mp hy i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      rw [ite_eq_left hi, ite_eq_left hyi]
    · rw [ite_eq_right hi]
      exact ite_nonneg (hw i) le_rfl
  have hproper : (⋂ i ∈ s, A i) ≠ Set.univ := by
    intro heq
    exact hlt.not_ge (hle z (heq ▸ Set.mem_univ _))
  obtain ⟨y, hy, i, _, hfront⟩ := Lumii.exists_frontier_member_of_closed_inter s A
    (fun i _ => hclosed i) ⟨x, hx⟩ hproper
  exact ⟨i, y, hfront, hle y hy⟩

theorem caps_frontier {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (hd : 2 ≤ Module.finrank ℝ E)
    (a : ι → E) (b w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {x z : E}
    (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hlt : caps a b w z < caps a b w x) :
    ∃ (i : ι) (y : E), a i ≠ 0 ∧ |b i| ≤ ‖a i‖ ∧ ‖y‖ = 1 ∧
      ⟪a i, y⟫_ℝ = b i ∧ caps a b w x ≤ caps a b w y := by
  let S := Metric.sphere (0 : E) 1
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank hd) (0 : E) 1)
  let f (i : ι) (u : S) := ⟪a i, (u : E)⟫_ℝ
  have hcont (i : ι) : Continuous (f i) := continuous_const.inner continuous_subtype_val
  obtain ⟨i, y, hfront, hle⟩ := weighted_frontier (fun i u => b i ≤ f i u)
    (fun i => isClosed_le continuous_const (hcont i)) w hw
    (x := ⟨x, by simpa [S, Metric.mem_sphere] using hx⟩)
    (z := ⟨z, by simpa [S, Metric.mem_sphere] using hz⟩) hlt
  have heq : b i = f i y := frontier_le_subset_eq continuous_const (hcont i) hfront
  have hne : a i ≠ 0 := by
    intro ha
    have huniv : {u : S | b i ≤ f i u} = Set.univ := by
      simp [heq, f, ha]
    rw [huniv, frontier_univ] at hfront
    exact Set.notMem_empty _ hfront
  have hy : ‖(y : E)‖ = 1 := by simp [S]
  refine ⟨i, y, hne, ?_, hy, heq.symm, hle⟩
  rw [heq]
  simpa [f, hy] using abs_real_inner_le_norm (a i) (y : E)

theorem balls_frontier {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (p : ι → E) (r : ι → ℝ) (s : ι → Bool)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {x z : E}
    (hlt : balls p r s w z < balls p r s w x) :
    ∃ (i : ι) (y : E), dist y (p i) = r i ∧ balls p r s w x ≤ balls p r s w y := by
  classical
  have hcont (i : ι) : Continuous (fun u => dist u (p i)) := continuous_id.dist continuous_const
  have hclosed (i : ι) : IsClosed {u | ballHit (p i) (r i) (s i) u} := by
    cases s i <;> simp only [ballHit, Bool.false_eq_true, ↓reduceIte]
    · exact isClosed_le continuous_const (hcont i)
    · exact isClosed_le (hcont i) continuous_const
  obtain ⟨i, y, hfront, hle⟩ := weighted_frontier (fun i => ballHit (p i) (r i) (s i))
    hclosed w hw (x := x) (z := z) hlt
  refine ⟨i, y, ?_, hle⟩
  cases hs : s i <;> simp only [ballHit, hs, Bool.false_eq_true, ↓reduceIte] at hfront
  · exact Eq.symm (frontier_le_subset_eq continuous_const (hcont i) hfront)
  · exact frontier_le_subset_eq (hcont i) continuous_const hfront

end

end Lumii.Reduction
