import Lumii.Tangent.Rows

/-! The two rows per cap realize the two-copy depth pointwise. -/

open Lumii.SphereChart Lumii.CapTransfer Lumii.SphereDepth
open scoped Classical

namespace Lumii.Tangent

theorem depth_eq {I : Type} [Fintype I] (a : I → Space) (b w : I → ℝ)
    (r : ℝ) (x : Plane) :
    depth a b w r x =
      copies (regularSideWeight a b w) (second a b w r) (shift a b r) x := by
  unfold depth circleScore copies second regularSideWeight extra
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool, add_comm]
  by_cases hr : IsRegular a b i
  · have hm : mass a b w i = 0 := ite_eq_right (inactive a b hr)
    by_cases hlt : (a i) 2 < b i <;>
      simp only [center, baseCenter, square, inside, exterior, hr, true_and,
        Bool.true_eq_false, ite_true, ite_false, regInside, regOutside, hlt,
        pair, hm, ite_self, zero_add, add_zero, side, regCenter,
        regRadiusSq, sub_add_eq_sub_sub_swap]
  · simp only [center, baseCenter, square, inside, exterior,
      hr, false_and, ite_false, ite_true, Bool.false_eq_true, arm, ite_self,
      zero_add, add_zero, pair, sub_add_eq_sub_sub_swap]

theorem hits_eq {I : Type} [Fintype I] (a : I → Space) (b w : I → ℝ)
    (x : Plane) : hits a b w x = singletonLiftWeight a b w x := by
  unfold hits
  rw [singletonLiftWeight_eq_tipWeight]
  unfold tipWeight
  rw [sum_subtype_ite (active a b) (fun i => if project (tip (a i)) = x then w i else 0)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : active a b i
  · simp only [slot, mass, ite_eq_left h]
  · simp only [mass, ite_eq_right h, ite_self]

end Lumii.Tangent
