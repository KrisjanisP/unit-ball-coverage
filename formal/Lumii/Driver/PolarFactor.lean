import Mathlib.Analysis.Matrix.Order

namespace Lumii.Driver.Consensus

open scoped MatrixOrder

variable (A : Matrix (Fin 3) (Fin 3) ℝ)

/-- A positive determinant makes the orthogonal polar factor a rotation. -/
theorem polar_factor (hA : 0 < A.det) :
    ∃ R H : Matrix (Fin 3) (Fin 3) ℝ, R.transpose * R = 1 ∧ R.det = 1 ∧
      H.PosSemidef ∧ H * H = A.transpose * A ∧ A = R * H := by
  have hB : (A.transpose * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  let H := CFC.sqrt (A.transpose * A)
  have hH : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsq : H * H = A.transpose * A := CFC.sqrt_mul_sqrt_self _ hB.nonneg
  have hdet : H.det = A.det := by
    unfold H
    rw [hB.det_sqrt, RCLike.sqrt_real, Matrix.det_mul, Matrix.det_transpose,
      ← sq, Real.sqrt_sq hA.le]
  have hu : IsUnit H.det := hdet.symm ▸ hA.ne'.isUnit
  refine ⟨A * H⁻¹, H, ?_, ?_, hH, hsq, (H.nonsing_inv_mul_cancel_right A hu).symm⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hH.isHermitian.isSymm.eq,
      ← Matrix.mul_assoc _ A _, Matrix.mul_assoc _ _ A, ← hsq,
      H.nonsing_inv_mul_cancel_left H hu, H.mul_nonsing_inv hu]
  · rw [Matrix.det_mul, ← hdet, mul_comm, H.det_nonsing_inv_mul_det hu]

end Lumii.Driver.Consensus
