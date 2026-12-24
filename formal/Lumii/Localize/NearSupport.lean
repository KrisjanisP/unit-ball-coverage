import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Data.Finset.Option

/-!
A nearest point of a finite intersection of closed balls, other than the
query point itself, is determined by at most `finrank ℝ E` tight labels.
-/

namespace Lumii.Localize.Nearest

open Filter Metric Topology

def Closest {E : Type*} [MetricSpace E] (s x : E) (S : Set E) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, dist s y ≤ dist s x → y = x

def lens {E ι : Type*} [MetricSpace E] (p : ι → E) (r : ι → ℝ) (I : Finset ι) : Set E :=
  {y | ∀ i ∈ I, dist y (p i) ≤ r i}

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p : ι → E} {r : ι → ℝ} {I : Finset ι} {s x : E}

private theorem convex_lens : Convex ℝ (lens p r I) := by
  intro y hy z hz a b ha hb hab i hi
  exact convex_closedBall (p i) (r i) (hy i hi) (hz i hi) ha hb hab

-- Each slack constraint holds throughout a neighbourhood of x. Finiteness
-- lets us impose all these neighbourhood conditions at once.
private theorem min_tight (hx : x ∈ lens p r I)
    (hmin : IsMinOn (fun y => dist y s) (lens p r I) x) :
    IsMinOn (fun y => dist y s) (lens p r (I.filter fun i => dist x (p i) = r i)) x := by
  let T := I.filter fun i => dist x (p i) = r i
  have hxT : x ∈ lens p r T := fun i hi => hx i (Finset.mem_filter.mp hi).1
  have hnear : ∀ᶠ y in 𝓝[lens p r T] x, ∀ i ∈ I, dist y (p i) ≤ r i := by
    apply (eventually_all_finset I).mpr
    intro i hi
    rcases (hx i hi).lt_or_eq with hlt | heq
    · exact mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds_of_mem (mem_ball.mpr hlt))
    · have hT : ∀ᶠ y in 𝓝[lens p r T] x, y ∈ lens p r T := self_mem_nhdsWithin
      exact hT.mono fun _ hy => hy i (Finset.mem_filter.mpr ⟨hi, heq⟩)
  exact IsMinOn.of_isLocalMinOn_of_convexOn hxT (hnear.mono (isMinOn_iff.mp hmin))
    (convexOn_dist s convex_lens)

private theorem closest_of_min {S : Set E} (hc : Convex ℝ S) (hx : x ∈ S)
    (hmin : IsMinOn (fun y => dist y s) S x) : Closest s x S := by
  refine ⟨hx, ?_⟩
  intro y hy hle
  by_contra hne
  have hyb : y ∈ closedBall s (dist x s) := by
    rw [mem_closedBall, dist_comm y s, dist_comm x s]
    exact hle
  have hxb : x ∈ closedBall s (dist x s) := mem_closedBall.mpr le_rfl
  have hmid : midpoint ℝ y x ∈ ball s (dist x s) := by
    rw [midpoint_eq_smul_add, smul_add]
    exact combo_mem_ball_of_ne hyb hxb hne (invOf_pos.mpr two_pos)
      (invOf_pos.mpr two_pos) invOf_two_add_invOf_two
  exact (mem_ball.mp hmid).not_ge (isMinOn_iff.mp hmin _ (hc.midpoint_mem hy hx))

variable [FiniteDimensional ℝ E]

-- The open ball of strictly better points must occur in every infeasible
-- subfamily: x witnesses feasibility of every subfamily of closed balls.
private theorem small_min (hx : x ∈ lens p r I)
    (hmin : IsMinOn (fun y => dist y s) (lens p r I) x) :
    ∃ J ⊆ I, J.card ≤ Module.finrank ℝ E ∧ IsMinOn (fun y => dist y s) (lens p r J) x := by
  let F : Option ι → Set E
    | none => ball s (dist x s)
    | some i => closedBall (p i) (r i)
  have hconv : ∀ i ∈ I.insertNone, Convex ℝ (F i) :=
    Finset.forall_mem_insertNone.mpr ⟨convex_ball _ _, fun _ _ => convex_closedBall _ _⟩
  have hfail : ¬ ∀ K ⊆ I.insertNone, K.card ≤ Module.finrank ℝ E + 1 →
      (⋂ i ∈ K, F i).Nonempty := by
    intro hall
    obtain ⟨y, hy⟩ := Convex.helly_theorem' hconv hall
    rw [Set.mem_iInter₂, Finset.forall_mem_insertNone] at hy
    exact (mem_ball.mp hy.1).not_ge (isMinOn_iff.mp hmin y hy.2)
  obtain ⟨K, hK, hbad⟩ := not_forall₂.mp hfail
  obtain ⟨hcard, hempty⟩ := not_imp.mp hbad
  have hnone : none ∈ K := by
    by_contra hn
    refine hempty ⟨x, Set.mem_iInter₂.mpr ?_⟩
    rintro (_ | i) hi
    · exact (hn hi).elim
    · exact hx i (Finset.some_mem_insertNone.mp (hK hi))
  refine ⟨K.eraseNone, fun _ hi => Finset.some_mem_insertNone.mp (hK (Finset.mem_eraseNone.mp hi)),
    ?_, isMinOn_iff.mpr ?_⟩
  · rw [Finset.card_eraseNone_of_mem hnone]
    exact Nat.sub_le_iff_le_add.mpr hcard
  · intro y hy
    apply le_of_not_gt
    intro hlt
    refine hempty ⟨y, Set.mem_iInter₂.mpr ?_⟩
    rintro (_ | i) hi
    · exact mem_ball.mpr hlt
    · exact hy i (Finset.mem_eraseNone.mpr hi)

/-- At most one tight label per dimension suffices to determine the nearest
point uniquely. At least one of the selected balls excludes the query. -/
theorem exists_near_support (hx : x ∈ lens p r I) (hs : s ≠ x)
    (hmin : ∀ y ∈ lens p r I, dist s x ≤ dist s y) :
    ∃ J ⊆ I, J.Nonempty ∧ J.card ≤ Module.finrank ℝ E ∧
      (∀ j ∈ J, dist x (p j) = r j) ∧ (∃ j ∈ J, r j < dist s (p j)) ∧
      Closest s x (lens p r J) := by
  have hm : IsMinOn (fun y => dist y s) (lens p r I) x := by
    refine isMinOn_iff.mpr fun y hy => ?_
    simpa only [dist_comm s] using hmin y hy
  have ht := min_tight hx hm
  obtain ⟨J, hJ, hcard, hJmin⟩ := small_min (fun i hi => hx i (Finset.mem_filter.mp hi).1) ht
  have hsub : J ⊆ I := fun _ hj => (Finset.mem_filter.mp (hJ hj)).1
  have hc := closest_of_min convex_lens (fun i hi => hx i (hsub hi)) hJmin
  have hout : ∃ j ∈ J, r j < dist s (p j) := by
    by_contra! hin
    exact hs (hc.2 s hin (by rw [dist_self]; exact dist_nonneg))
  exact ⟨J, hsub, ⟨hout.choose, hout.choose_spec.1⟩, hcard,
    fun _ hj => (Finset.mem_filter.mp (hJ hj)).2, hout, hc⟩

end Lumii.Localize.Nearest
