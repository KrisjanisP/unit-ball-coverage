import Lumii.LimitCoverage

/-!
A tight optimal centre for a nonempty finite family of closed balls, and the
reduction to closed halfspace caps on an anchor sphere. The cap solver and
its cost are not constructed here.
-/

open Set
open scoped InnerProductSpace

namespace Lumii

/-- A nonempty proper intersection of finitely many closed sets contains
a point on the frontier of at least one member of the family. -/
theorem exists_frontier_member_of_closed_inter {X ι : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] (s : Finset ι) (A : ι → Set X)
    (hclosed : ∀ i ∈ s, IsClosed (A i))
    (hne : (⋂ i ∈ s, A i).Nonempty) (hproper : (⋂ i ∈ s, A i) ≠ Set.univ) :
    ∃ x ∈ ⋂ i ∈ s, A i, ∃ i ∈ s, x ∈ frontier (A i) := by
  have hK : IsClosed (⋂ i ∈ s, A i) := isClosed_biInter hclosed
  obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr ⟨hne, hproper⟩
  have hxK := hK.frontier_subset hx
  refine ⟨x, hxK, ?_⟩
  by_contra hn
  apply (mem_frontier_iff_notMem_interior hxK).mp hx
  rw [Finset.interior_iInter]
  refine Set.mem_iInter₂.mpr fun i hi => ?_
  exact (mem_interior_iff_notMem_frontier (Set.mem_iInter₂.mp hxK i hi)).mpr
    (fun hxi => hn ⟨i, hi, hxi⟩)

/-- Some maximum-depth centre lies at distance exactly `r` from an input site. -/
theorem exists_tight_closedBall_max {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [Fintype ι] [Nonempty ι]
    (p : ι → E) {r : ℝ} (hr : 0 ≤ r) :
    ∃ (c : E) (i : ι), dist c (p i) = r ∧
      ∀ y : E, closedBallDepth p r y ≤ closedBallDepth p r c := by
  classical
  let covered (y : E) : Finset ι := Finset.univ.filter fun i => dist y (p i) ≤ r
  have hdepth (y : E) : closedBallDepth p r y = (covered y).card := rfl
  let S : Set ℕ := Set.range (closedBallDepth p r)
  have hB : BddAbove S := by
    refine ⟨Fintype.card ι, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (hdepth y).trans_le (Finset.card_le_univ (covered y))
  have hSn : S.Nonempty := ⟨_, Set.mem_range_self (0 : E)⟩
  obtain ⟨x, hx⟩ : sSup S ∈ S := Nat.sSup_mem hSn hB
  have hmax (y : E) : closedBallDepth p r y ≤ closedBallDepth p r x := by
    rw [hx]
    exact le_csSup hB (Set.mem_range_self y)
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hj : j ∈ covered (p j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa only [dist_self] using hr⟩
  have hs : (covered x).Nonempty := by
    apply Finset.card_pos.mp
    exact (Finset.card_pos.mpr ⟨j, hj⟩).trans_le (by simpa only [hdepth] using hmax (p j))
  let A : ι → Set E := fun i => Metric.closedBall (p i) r
  let K : Set E := ⋂ i ∈ covered x, A i
  have hxK : x ∈ K := Set.mem_iInter₂.mpr fun _ hi =>
    Metric.mem_closedBall.mpr (Finset.mem_filter.mp hi).2
  have hproper : K ≠ Set.univ := by
    obtain ⟨i, hi⟩ := hs
    have hsub : K ⊆ A i := fun _ hy => Set.mem_iInter₂.mp hy i hi
    have hbounded : Bornology.IsBounded K := Metric.isBounded_closedBall.subset hsub
    intro heq
    exact NormedSpace.unbounded_univ ℝ E (heq ▸ hbounded)
  obtain ⟨c, hc, i, _, hci⟩ := exists_frontier_member_of_closed_inter (covered x) A
    (fun _ _ => Metric.isClosed_closedBall) ⟨x, hxK⟩ hproper
  have hsub : covered x ⊆ covered c := by
    intro k hk
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ k, Metric.mem_closedBall.mp (Set.mem_iInter₂.mp hc k hk)⟩
  refine ⟨c, i, Metric.mem_sphere.mp (Metric.frontier_closedBall_subset_sphere hci), ?_⟩
  intro y
  exact (hmax y).trans (by simpa only [hdepth] using Finset.card_le_card hsub)

section Anchor

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On an anchor sphere the original closed-ball test is a closed halfspace test. -/
theorem dist_anchor_le_iff (p q : E) {u : E} {r : ℝ} (hu : ‖u‖ = r) :
    dist (p + u) q ≤ r ↔ ‖q - p‖ ^ 2 / 2 ≤ ⟪q - p, u⟫_ℝ := by
  have hr : 0 ≤ r := hu ▸ norm_nonneg u
  rw [dist_comm, dist_eq_norm, show q - (p + u) = (q - p) - u by abel,
    ← sq_le_sq₀ (norm_nonneg _) hr, norm_sub_sq_real, hu]
  constructor <;> intro h <;> linarith

variable [Fintype ι]

/-- Count all input labels whose closed halfspace contains the anchor vector. -/
noncomputable def anchorCapDepth (p : ι → E) (i : ι) (u : E) : ℕ :=
  depth (fun j (v : E) => ⟪p j - p i, v⟫_ℝ) (fun j => ‖p j - p i‖ ^ 2 / 2) u

theorem closedBallDepth_on_anchor (p : ι → E) (i : ι) {u : E} {r : ℝ} (hu : ‖u‖ = r) :
    closedBallDepth p r (p i + u) = anchorCapDepth p i u := by
  classical
  unfold closedBallDepth anchorCapDepth depth
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact dist_anchor_le_iff (p i) (p j) hu

/-- If every anchor returns a deepest point of its closed caps, any anchor
with greatest returned cap depth gives an ambient optimum. The pointwise
equivalence also identifies the exact original covered labels. -/
theorem optimal_of_anchor_cap_maxima [Nontrivial E] (p : ι → E) {r : ℝ} (hr : 0 ≤ r)
    (U : ι → E) (hU : ∀ i, ‖U i‖ = r)
    (hcap : ∀ i v, ‖v‖ = r → anchorCapDepth p i v ≤ anchorCapDepth p i (U i))
    (a : ι) (hbest : ∀ i, anchorCapDepth p i (U i) ≤ anchorCapDepth p a (U a)) :
    (∀ y : E, closedBallDepth p r y ≤ closedBallDepth p r (p a + U a)) ∧
      (∀ j, dist (p a + U a) (p j) ≤ r ↔ ‖p j - p a‖ ^ 2 / 2 ≤ ⟪p j - p a, U a⟫_ℝ) := by
  let : Nonempty ι := ⟨a⟩
  obtain ⟨c, i, hi, hmax⟩ := exists_tight_closedBall_max p hr
  have hv : ‖c - p i‖ = r := by simpa only [dist_eq_norm] using hi
  have hc : p i + (c - p i) = c := by abel
  have hscore : closedBallDepth p r c = anchorCapDepth p i (c - p i) := by
    simpa only [hc] using closedBallDepth_on_anchor p i hv
  constructor
  · intro y
    calc
      closedBallDepth p r y ≤ closedBallDepth p r c := hmax y
      _ = anchorCapDepth p i (c - p i) := hscore
      _ ≤ anchorCapDepth p i (U i) := hcap i _ hv
      _ ≤ anchorCapDepth p a (U a) := hbest i
      _ = closedBallDepth p r (p a + U a) := (closedBallDepth_on_anchor p a (hU a)).symm
  · exact fun j => dist_anchor_le_iff (p a) (p j) (hU a)

end Anchor
end Lumii
