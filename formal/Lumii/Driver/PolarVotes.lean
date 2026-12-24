import Lumii.Driver.PolarError
import Lumii.Driver.PolarFactor
import Lumii.Driver.VoteEnumerate

/-! Polar correction of translation votes and stability from endpoint certificates. -/

open Lumii.SphereChart Matrix

namespace Lumii.Driver.Consensus
noncomputable section

/-- A small Gram defect and positive determinant give a rotation whose votes
are uniformly close on source points of norm less than 100. -/
theorem polar_votes (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : 0 < A.det)
    (hdefect : ∑ i, ∑ j, ((A.transpose * A - 1) i j) ^ 2 < ((1 : ℝ) / 10 ^ 13) ^ 2) :
    ∃ R H : Matrix (Fin 3) (Fin 3) ℝ, R.transpose * R = 1 ∧ R.det = 1 ∧
      H.PosSemidef ∧ H * H = A.transpose * A ∧ A = R * H ∧
      Isometry (act (matrixRows R)) ∧
      ∀ (n : ℕ) (p q : Fin n → Space), (∀ i, ‖p i‖ < 100) → ∀ i,
        dist (vote (matrixRows A) p q i) (vote (matrixRows R) p q i) < (1 : ℝ) / 10 ^ 11 := by
  obtain ⟨R, H, hR, hdet, hH, hsq, ha⟩ := polar_factor A hA
  refine ⟨R, H, hR, hdet, hH, hsq, ha, ?_, ?_⟩
  · apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← act_isometry R hR (x - y)]
    simp only [act_matrixRows, WithLp.ofLp_sub, mulVec_sub, WithLp.toLp_sub]
  · intro n p q hp i
    have hdiff : vote (matrixRows R) p q i - vote (matrixRows A) p q i =
        act (matrixRows A) (p i) - act (matrixRows R) (p i) := by
      unfold vote
      abel
    rw [dist_comm, dist_eq_norm, hdiff]
    apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
    have hnonneg : 0 ≤ ∑ j, ∑ l, ((A.transpose * A - 1) j l) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm : ‖p i‖ ^ 2 ≤ (100 : ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr (hp i).le
    calc
      _ ≤ (∑ j, ∑ l, ((A.transpose * A - 1) j l) ^ 2) * ‖p i‖ ^ 2 :=
        polar_error A R H hR hH hsq ha (p i)
      _ ≤ (∑ j, ∑ l, ((A.transpose * A - 1) j l) ^ 2) * (100 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hnorm hnonneg
      _ < ((1 : ℝ) / 10 ^ 13) ^ 2 * (100 : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_right hdefect (by norm_num)
      _ = ((1 : ℝ) / 10 ^ 11) ^ 2 := by norm_num

/-- The endpoints for the original votes certify the same global depth
witness, fixed query labels, overlap graph, and maximum-clique mean labels
for every allowed perturbation. Depth and clique size can differ. -/
theorem stable_registration {n d k : ℕ} {v : Fin n → Space} {r δ : ℝ}
    {y t : Space} {B : AxisBox} {C : Finset (Fin n)}
    (hδ : 0 ≤ δ) (hδr : δ ≤ r)
    (hwit : d ≤ (hits v (r - δ) y).card)
    (hroot : ∀ i j, B.lo j ≤ v i j - (r + δ) ∧ v i j + (r + δ) ≤ B.hi j)
    (depthCert : BoxCert v (r + δ) d B)
    (hfixed : hits v (r - δ) t = hits v (r + δ) t)
    (hedges : ∀ i j, i ≠ j →
      (dist (v i) (v j) ≤ 2 * (r - δ) ↔ dist (v i) (v j) ≤ 2 * (r + δ)))
    (cliqueCert : CliqueCert (overlap v r) Finset.univ k)
    (hC : Clique (overlap v r) C) (hsize : C.card = k) (hk : 0 < k)
    (hmeans : ∀ D ∈ kCliques (overlap v r) Finset.univ k,
      hits v (r - 2 * δ) (meanVote v D) = hits v (r + 2 * δ) (meanVote v D)) :
    ∀ w : Fin n → Space, (∀ i, dist (v i) (w i) ≤ δ) →
      ((hits w r y).card = d ∧ ∀ z : Space, (hits w r z).card ≤ d) ∧
      hits w r t = hits v r t ∧
      overlap v r = overlap w r ∧
      Clique (overlap w r) C ∧
      IsGreatest {m : ℕ | ∃ D, Clique (overlap w r) D ∧ D.card = m} k ∧
      kCliques (overlap v r) Finset.univ k = kCliques (overlap w r) Finset.univ k ∧
      ∀ D ∈ kCliques (overlap v r) Finset.univ k,
        hits w r (meanVote w D) = hits v r (meanVote v D) := by
  intro w hmove
  obtain ⟨hclique, hmax, _⟩ := stable_maximum_clique hδ hedges hmove cliqueCert hC hsize
  exact ⟨stable_depth hδ hδr hwit hroot depthCert hmove, stable_fixed_hits hδ hmove hfixed,
    stable_overlap hδ hedges hmove, hclique, hmax, stable_clique_means hδ hedges hmove hk hmeans⟩

end
end Lumii.Driver.Consensus
