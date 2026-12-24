import Mathlib

/-! A perturbation estimate for the volumes of tetrahedra. Each of the
six determinant products changes by at most `24*M*A^2`. -/

namespace Lumii.Driver.Consensus

private lemma det_term_bound {A M e a b : ℝ} (he : |e| ≤ 2*M)
    (ha : |a| ≤ 2*A) (hb : |b| ≤ 2*A) : |e*a*b| ≤ 8*M*A^2 := by
  have hM := (abs_nonneg e).trans he
  have hA := (abs_nonneg a).trans ha
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (2*M)*(2*A)*(2*A) := by gcongr
    _ = _ := by ring

private lemma det_product_error {A M a b c x y z : ℝ}
    (ha : |a| ≤ 2*A) (hb : |b| ≤ 2*A) (hy : |y| ≤ 2*A) (hz : |z| ≤ 2*A)
    (hea : |a-x| ≤ 2*M) (heb : |b-y| ≤ 2*M) (hec : |c-z| ≤ 2*M) :
    dist (a*b*c) (x*y*z) ≤ 24*M*A^2 := by
  rw [Real.dist_eq, show a*b*c - x*y*z =
    (c-z)*a*b + (b-y)*a*z + (a-x)*y*z by ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (det_term_bound hec ha hb) (det_term_bound heb ha hz)))
    (det_term_bound hea hy hz)).trans ?_)
  exact le_of_eq (by ring)

theorem det_error {A M : ℝ} (hM : 0 ≤ M) (hMA : 2*M ≤ A)
    (X Y : Matrix (Fin 3) (Fin 3) ℝ) (hx : ∀ i j, |X i j| ≤ A)
    (he : ∀ i j, |Y i j - X i j| ≤ 2*M) : |Y.det-X.det| ≤ 144*M*A^2 := by
  have hx' (i j) : |X i j| ≤ 2*A := by linarith only [hx i j, hM, hMA]
  have hy (i j) : |Y i j| ≤ 2*A := by
    calc
      |Y i j| = |(Y i j - X i j) + X i j| := by rw [sub_add_cancel]
      _ ≤ |Y i j - X i j| + |X i j| := abs_add_le _ _
      _ ≤ 2*A := by linarith only [he i j, hx i j, hMA]
  have term (i j k : Fin 3) :
      dist (Y 0 i * Y 1 j * Y 2 k) (X 0 i * X 1 j * X 2 k) ≤ 24*M*A^2 :=
    det_product_error (hy 0 i) (hy 1 j) (hx' 1 j) (hx' 2 k) (he 0 i) (he 1 j) (he 2 k)
  rw [← Real.dist_eq, Matrix.det_fin_three, Matrix.det_fin_three]
  have h₁ := dist_sub_sub_le_of_le (term 0 1 2) (term 0 2 1)
  have h₂ := dist_sub_sub_le_of_le h₁ (term 1 0 2)
  have h₃ := dist_add_add_le_of_le h₂ (term 1 2 0)
  have h₄ := dist_add_add_le_of_le h₃ (term 2 0 1)
  exact (dist_sub_sub_le_of_le h₄ (term 2 1 0)).trans (le_of_eq (by ring))

end Lumii.Driver.Consensus
