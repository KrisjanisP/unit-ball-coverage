import Lumii.Driver.VoteBoxes

/-! Stability of labelled inliers at a reference translation or a chosen mean,
and global depth bounds from boxes containing the votes themselves. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus
noncomputable section
open scoped Classical

variable {n : ℕ} {v w : Fin n → Space} {r δ η : ℝ} {y z : Space} {S : Finset (Fin n)}

private theorem mem_hits_iff {i : Fin n} : i ∈ hits v r y ↔ dist y (v i) ≤ r := by
  simp [hits]

/-- Agreement at the two closed thresholds preserves each label, even when
both its vote and the query move. -/
theorem stable_hits (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hmove : ∀ i, dist (v i) (w i) ≤ δ) (hquery : dist y z ≤ η)
    (hend : hits v (r - (δ + η)) y = hits v (r + (δ + η)) y) :
    hits w r z = hits v r y := by
  apply Finset.ext
  intro i
  have he := Finset.ext_iff.mp hend i
  simp only [mem_hits_iff] at he ⊢
  have hi := hmove i
  constructor
  · intro h
    have large : dist y (v i) ≤ r + (δ + η) := by
      rw [dist_comm] at hi
      linarith only [dist_triangle4 y z (w i) (v i), hquery, h, hi]
    exact (he.mpr large).trans (sub_le_self _ (add_nonneg hδ hη))
  · intro h
    have small := he.mpr (h.trans (le_add_of_nonneg_right (add_nonneg hδ hη)))
    rw [dist_comm] at hquery
    linarith only [dist_triangle4 z y (v i) (w i), hquery, small, hi]

theorem stable_fixed_hits (hδ : 0 ≤ δ) (hmove : ∀ i, dist (v i) (w i) ≤ δ)
    (hend : hits v (r - δ) y = hits v (r + δ) y) : hits w r y = hits v r y := by
  exact stable_hits hδ le_rfl hmove (dist_self y).le (by simpa only [add_zero] using hend)

def meanVote (v : Fin n → Space) (S : Finset (Fin n)) : Space :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i

theorem dist_meanVote_le (hS : S.Nonempty) (hmove : ∀ i, dist (v i) (w i) ≤ δ) :
    dist (meanVote v S) (meanVote w S) ≤ δ := by
  have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  rw [meanVote, meanVote, dist_eq_norm, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcard.le), inv_mul_le_iff₀ hcard]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => by simpa only [dist_eq_norm] using hmove i

/-- The same labels define both means. All votes are tested, not just those in `S`. -/
theorem stable_mean_hits (hδ : 0 ≤ δ) (hS : S.Nonempty)
    (hmove : ∀ i, dist (v i) (w i) ≤ δ)
    (hend : hits v (r - 2 * δ) (meanVote v S) = hits v (r + 2 * δ) (meanVote v S)) :
    hits w r (meanVote w S) = hits v r (meanVote v S) := by
  rw [two_mul] at hend
  exact stable_hits hδ hδ hmove (dist_meanVote_le hS hmove) hend

variable {B : AxisBox} {k : ℕ}

def AxisBox.clamp (B : AxisBox) (y : Space) : Space :=
  WithLp.toLp 2 fun j => (Set.projIcc (B.lo j) (B.hi j) (B.ordered j) (y j)).val

theorem AxisBox.clamp_mem (B : AxisBox) (y : Space) : B.clamp y ∈ B :=
  fun j => (Set.projIcc (B.lo j) (B.hi j) (B.ordered j) (y j)).property

theorem AxisBox.dist_clamp_le {x : Space} (hx : x ∈ B) (y : Space) :
    dist (B.clamp y) x ≤ dist y x := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  apply Finset.sum_le_sum
  intro j _
  apply pow_le_pow_left₀ dist_nonneg
  have hxj : x j ∈ Set.Icc (B.lo j) (B.hi j) := hx j
  simpa only [clamp, WithLp.ofLp_toLp, Set.projIcc_of_mem (B.ordered j) hxj, Subtype.dist_eq,
    NNReal.coe_one, one_mul, Real.dist_eq] using
    (LipschitzWith.projIcc (B.ordered j)).dist_le_mul (y j) (x j)

theorem hits_subset_clamp (hv : ∀ i, v i ∈ B) (y : Space) :
    hits v r y ⊆ hits v r (B.clamp y) := by
  intro i hi
  exact mem_hits_iff.mpr ((AxisBox.dist_clamp_le (hv i) y).trans (mem_hits_iff.mp hi))

/-- The root need only contain the votes, not the full vote balls. -/
theorem BoxCert.global_bound_of_votes_mem (cert : BoxCert v r k B)
    (hv : ∀ i, v i ∈ B) (y : Space) : (hits v r y).card ≤ k := by
  exact (Finset.card_le_card (hits_subset_clamp hv y)).trans (cert.bound (B.clamp_mem y))

end
end Lumii.Driver.Consensus
