import Lumii.Driver.Consensus
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Bound the change in each transformed point from a supplied polar
factorization. The positive semidefinite factor need not be invertible. -/

open Lumii.SphereChart Matrix
open scoped InnerProductSpace

namespace Lumii.Driver.Consensus
noncomputable section

def matrixRows (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix3 :=
  (WithLp.toLp 2 (A 0), WithLp.toLp 2 (A 1), WithLp.toLp 2 (A 2))

theorem act_matrixRows (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Space) :
    act (matrixRows A) x = WithLp.toLp 2 (A.mulVec x.ofLp) := by
  have row (i : Fin 3) : ⟪(WithLp.toLp 2 (A i) : Space), x⟫_ℝ = A.mulVec x.ofLp i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial, dotProduct_comm]
    rfl
  ext i
  fin_cases i
  · exact row 0
  · exact row 1
  · exact row 2

theorem act_isometry (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) (x : Space) :
    ‖act (matrixRows R) x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    act_matrixRows, star_trivial]
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hR, one_mulVec]

private theorem act_sq_le (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Space) :
    ‖act (matrixRows A) x‖ ^ 2 ≤ (∑ i, ∑ j, (A i j) ^ 2) * ‖x‖ ^ 2 := by
  rw [act_matrixRows, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x.ofLp

/-- The squared Frobenius norm of the Gram error controls the squared
displacement relative to the orthogonal factor. -/
theorem polar_error (A R H : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1)
    (hH : H.PosSemidef) (hs : H * H = A.transpose * A) (ha : A = R * H) (x : Space) :
    ‖act (matrixRows A) x - act (matrixRows R) x‖ ^ 2 ≤
      (∑ i, ∑ j, ((A.transpose * A - 1) i j) ^ 2) * ‖x‖ ^ 2 := by
  let y := act (matrixRows H) x - x
  have diff : act (matrixRows A) x - act (matrixRows R) x = act (matrixRows R) y := by
    simp only [y, act_matrixRows, WithLp.ofLp_sub, mulVec_sub, mulVec_mulVec, ha, WithLp.toLp_sub]
  have cross : 0 ≤ ⟪act (matrixRows H) y, y⟫_ℝ := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, act_matrixRows, WithLp.ofLp_toLp,
      star_trivial] using hH.dotProduct_mulVec_nonneg y.ofLp
  have gram : act (matrixRows H) y + y = act (matrixRows (A.transpose * A - 1)) x := by
    simp only [y, act_matrixRows, WithLp.ofLp_sub, mulVec_sub, mulVec_mulVec, hs,
      sub_mulVec, one_mulVec, WithLp.toLp_sub]
    abel
  rw [diff, act_isometry R hR]
  refine le_trans ?_ (act_sq_le (A.transpose * A - 1) x)
  rw [← gram, norm_add_sq_real]
  exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) cross))

end
end Lumii.Driver.Consensus
