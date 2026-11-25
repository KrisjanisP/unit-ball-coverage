import Lumii.CoverageThresholds

/-!
Optimality of a given limit point for finite indexed coverage. The convergence
hypotheses do not assert existence of optimizers or of a convergent subsequence.
-/

open Filter
open scoped Topology

namespace Lumii

/-- Along a convergent family of points and thresholds, eventually no label
violated at the limit is covered. The thresholds need not approach from below. -/
theorem eventually_covered_labels_subset {X ι α : Type*}
    [TopologicalSpace X] [Finite ι] {l : Filter α}
    {f : ι → X → ℝ} {b : ι → ℝ} {c : α → ι → ℝ}
    {x : α → X} {xStar : X}
    (hx : Tendsto x l (𝓝 xStar))
    (hf : ∀ i, ContinuousAt (f i) xStar)
    (hc : ∀ i, Tendsto (fun n => c n i) l (𝓝 (b i))) :
    ∀ᶠ n in l, ∀ i, c n i ≤ f i (x n) → b i ≤ f i xStar := by
  classical
  apply eventually_all.mpr
  intro i
  by_cases hi : b i ≤ f i xStar
  · exact Eventually.of_forall fun _ _ => hi
  · have hlt := ((hf i).tendsto.comp hx).eventually_lt (hc i) (lt_of_not_ge hi)
    exact hlt.mono fun _ hn hcover => (not_lt_of_ge hcover hn).elim

/-- If the thresholds are eventually weaker and the moving point eventually
matches or beats each fixed candidate at those thresholds, the limit point is
optimal at the original thresholds. Moreover, eventually the expanded coverage
of the moving point consists of exactly the labels covered at the limit.
Identical constraints with distinct labels are counted separately. -/
theorem limit_point_optimal {X ι α : Type*}
    [TopologicalSpace X] [Fintype ι] {l : Filter α} [NeBot l]
    {K : Set X} {f : ι → X → ℝ} {b : ι → ℝ} {c : α → ι → ℝ}
    {x : α → X} {xStar : X}
    (hxK : xStar ∈ K)
    (hx : Tendsto x l (𝓝 xStar))
    (hf : ∀ i, ContinuousAt (f i) xStar)
    (hc : ∀ i, Tendsto (fun n => c n i) l (𝓝 (b i)))
    (hexpand : ∀ᶠ n in l, ∀ i, c n i ≤ b i)
    (hdom : ∀ y ∈ K, ∀ᶠ n in l, depth f (c n) y ≤ depth f (c n) (x n)) :
    (∀ y ∈ K, depth f b y ≤ depth f b xStar) ∧
      (∀ᶠ n in l, ∀ i, c n i ≤ f i (x n) ↔ b i ≤ f i xStar) := by
  classical
  have hsubset : ∀ᶠ n in l,
      (Finset.univ.filter fun i => c n i ≤ f i (x n)) ⊆
        (Finset.univ.filter fun i => b i ≤ f i xStar) := by
    filter_upwards [eventually_covered_labels_subset hx hf hc] with n hn
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hn i (Finset.mem_filter.mp hi).2⟩
  have hlower : ∀ᶠ n in l, ∀ y, depth f b y ≤ depth f (c n) y := by
    filter_upwards [hexpand] with n hn
    intro y
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, (hn i).trans (Finset.mem_filter.mp hi).2⟩
  constructor
  · intro y hy
    obtain ⟨n, ⟨hs, hl⟩, hd⟩ := ((hsubset.and hlower).and (hdom y hy)).exists
    exact (hl y).trans (hd.trans (Finset.card_le_card hs))
  · filter_upwards [hsubset, hlower, hdom xStar hxK] with n hs hl hd
    have heq := Finset.eq_of_subset_of_card_le hs ((hl xStar).trans hd)
    intro i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      Finset.ext_iff.mp heq i

/-- Closed-ball coverage counts input labels, including repeated locations. -/
noncomputable def closedBallDepth {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    (p : ι → X) (r : ℝ) (y : X) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => dist y (p i) ≤ r).card

private theorem closedBallDepth_eq {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    (p : ι → X) (r : ℝ) (y : X) :
    closedBallDepth p r y = depth (fun i z => -dist z (p i)) (fun _ => -r) y := by
  classical
  simp only [closedBallDepth, depth, neg_le_neg_iff]

/-- A convergent family of maximum-coverage centres for inflated closed balls.
At the limit the centre is optimal and its original label set is recovered. -/
theorem closedBall_limit_winner {X ι α : Type*} [PseudoMetricSpace X] [Fintype ι]
    {l : Filter α} [NeBot l] (p : ι → X) {r : ℝ} {R : α → ℝ}
    {x : α → X} {xStar : X}
    (hx : Tendsto x l (𝓝 xStar)) (hr : Tendsto R l (𝓝 r))
    (hout : ∀ᶠ n in l, r ≤ R n)
    (hwin : ∀ᶠ n in l, ∀ y, closedBallDepth p (R n) y ≤ closedBallDepth p (R n) (x n)) :
    (∀ y, closedBallDepth p r y ≤ closedBallDepth p r xStar) ∧
      (∀ᶠ n in l, ∀ i, dist (x n) (p i) ≤ R n ↔ dist xStar (p i) ≤ r) := by
  have h := limit_point_optimal (K := Set.univ) (f := fun i z => -dist z (p i))
    (b := fun _ => -r) (c := fun n _ => -(R n)) (Set.mem_univ xStar) hx
    (fun i => (continuous_id.dist (continuous_const (y := p i))).neg.continuousAt)
    (fun _ => hr.neg)
    (hout.mono fun _ hn _ => neg_le_neg hn)
    (fun y _ => hwin.mono fun n hn => by simpa only [← closedBallDepth_eq] using hn y)
  simpa only [Set.mem_univ, forall_const, ← closedBallDepth_eq, neg_le_neg_iff] using h

end Lumii
