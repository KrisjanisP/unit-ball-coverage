import Lumii.Localize.SkewRank
import Mathlib.LinearAlgebra.Matrix.Block

namespace Lumii.Localize.Nearest

theorem triangular_bound {α : Type} [LinearOrder α] [Fintype α] (b d : ℕ)
    (u : α → Fin b → ℚ) (v : α → MvPolynomial (Fin b) ℚ)
    (hd : ∀ i, (v i).totalDegree ≤ d)
    (hne : ∀ i, MvPolynomial.eval (u i) (v i) ≠ 0)
    (hz : ∀ i j, i < j → MvPolynomial.eval (u i) (v j) = 0) :
    Fintype.card α ≤ (b + d).choose d := by
  let V := MvPolynomial.restrictTotalDegree (Fin b) ℚ d
  let p : α → V := fun i => ⟨v i, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hd i)⟩
  let E : V →ₗ[ℚ] (α → ℚ) := LinearMap.pi fun i =>
    (MvPolynomial.aeval (R := ℚ) (u i)).toLinearMap.domRestrict V
  let M : Matrix α α ℚ := Matrix.of fun i j => MvPolynomial.eval (u i) (v j)
  have hM : M.IsLowerTriangular := fun i j hij => hz i j hij
  have hi : LinearIndependent ℚ p := by
    apply LinearIndependent.of_comp E
    exact Matrix.linearIndependent_cols_of_det_ne_zero (hM.det_ne_zero_iff.mpr hne)
  exact hi.fintype_card_le_finrank.trans (polynomial_rank b d)

end Lumii.Localize.Nearest
