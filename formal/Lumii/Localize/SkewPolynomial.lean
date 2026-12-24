import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Rat.Cast.CharZero

/-!
Encode a set by the nonconstant coefficients of a univariate polynomial.
Reading its value at a fixed point is affine in these coefficients.
-/

namespace Lumii.Localize.Nearest

open Polynomial

private noncomputable def tagProduct {ι : Type} (t : ι → ℚ) (A : Finset ι) : Polynomial ℚ :=
  ∏ i ∈ A, (1 - C (t i) * X)

private theorem tagProduct_degree {ι : Type} (t : ι → ℚ) (A : Finset ι) :
    (tagProduct t A).natDegree ≤ A.card := by
  unfold tagProduct
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ A, 1 := by
      refine Finset.sum_le_sum fun i _ => (natDegree_sub_le _ _).trans ?_
      exact max_le (by simp) (natDegree_mul_le.trans (by simp))
    _ = A.card := by simp

private theorem tagProduct_ne_zero {ι : Type} {t : ι → ℚ} (ht : Function.Injective t)
    (A : Finset ι) (j : ι) (hj : t j ≠ 0) :
    eval (t j)⁻¹ (tagProduct t A) ≠ 0 ↔ j ∉ A := by
  rw [tagProduct, eval_prod, Finset.prod_ne_zero_iff]
  have hfactor (i : ι) : eval (t j)⁻¹ (1 - C (t i) * X) ≠ 0 ↔ i ≠ j := by
    rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_ne_zero, ne_comm,
      Ne, mul_inv_eq_one₀ hj, ht.eq_iff]
  simp only [hfactor]
  exact ⟨fun h hjA => h j hjA rfl, fun h i hi hij => h (hij ▸ hi)⟩

private noncomputable def readAt (b : ℕ) (x : ℚ) : MvPolynomial (Fin b) ℚ :=
  1 + ∑ k : Fin b, MvPolynomial.X k * MvPolynomial.C (x ^ (k.val + 1))

private theorem readAt_degree (b : ℕ) (x : ℚ) : (readAt b x).totalDegree ≤ 1 := by
  unfold readAt
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C, add_zero]

private theorem eval_readAt {b : ℕ} {p : Polynomial ℚ} (hp : p.natDegree ≤ b)
    (h0 : p.coeff 0 = 1) (x : ℚ) :
    MvPolynomial.eval (fun k : Fin b => p.coeff (k.val + 1)) (readAt b x) = eval x p := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_range_succ',
    ← Fin.sum_univ_eq_sum_range, h0, pow_zero, one_mul, add_comm]
  simp [readAt]

theorem polynomial_separation {ι : Type} [Finite ι] (b d : ℕ) :
    ∃ (code : Finset ι → Fin b → ℚ) (test : Finset ι → MvPolynomial (Fin b) ℚ),
      (∀ B : Finset ι, B.card ≤ d → (test B).totalDegree ≤ d) ∧
      (∀ A B : Finset ι, A.card ≤ b →
        (MvPolynomial.eval (code A) (test B) ≠ 0 ↔ Disjoint A B)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let t : ι → ℚ := fun i => ((e i).val + 1 : ℕ)
  have ht : Function.Injective t := fun _ _ h =>
    e.injective (Fin.ext (Nat.succ.inj (Nat.cast_injective h)))
  have hn (i : ι) : t i ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  refine ⟨fun A k => (tagProduct t A).coeff (k.val + 1),
    fun B => ∏ j ∈ B, readAt b (t j)⁻¹, ?_, ?_⟩
  · intro B hB
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ B, 1 := Finset.sum_le_sum fun j _ => readAt_degree b (t j)⁻¹
      _ = B.card := by simp
      _ ≤ d := hB
  · intro A B hA
    have h0 : (tagProduct t A).coeff 0 = 1 := by
      simp [coeff_zero_eq_eval_zero, tagProduct, eval_prod]
    rw [map_prod, Finset.prod_ne_zero_iff, Finset.disjoint_right]
    simp only [eval_readAt ((tagProduct_degree t A).trans hA) h0,
      tagProduct_ne_zero ht A _ (hn _)]

end Lumii.Localize.Nearest
