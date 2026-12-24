import Lumii.OneCall.Enclose

/-! Enclosure and score bounds for the boosted copy of the planar cap instance. -/

open Lumii.SphereChart Lumii.CapTransfer

namespace Lumii.OneCall
noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] (a : I → Space) (b w : I → ℝ) (r : ℝ)

def boosted :=
  circleScore (secondCenter a b r) (secondQ a b r) (secondInside a b w r) (secondOutside a b w r)

def fence := bound (secondCenter a b r) (secondQ a b r)

def outside := ∑ i : RegIndex a b, regOutside a b w i.val

variable {r}

theorem boost_far (x : Plane) (hx : fence a b r ≤ ‖x‖) :
    regularSideWeight a b w x = outside a b w ∧ boosted a b w r x = outside a b w := by
  have hfar := beyond (secondCenter a b r) (secondQ a b r) hx
  constructor
  · rw [← circleScore_reg_eq_side]
    exact exterior _ _ _ _ (fun i => hfar (Sum.inl i))
  · unfold boosted
    rw [exterior _ _ _ _ hfar]
    simp [Fintype.sum_sum_type, secondOutside, outside]

theorem boost_le (hw : ∀ i, 0 ≤ w i) (hr : 0 < r)
    (hsep : ∀ t ∈ tipPoints a b, ∀ t' ∈ tipPoints a b, t ≠ t' → 4 * r < dist t t')
    (x : Plane) :
    boosted a b w r x ≤ 2 * (totalWeight w + 1) + regularSideWeight a b w x +
      tipWeight a b w x := by
  by_cases ht : x ∈ tipPoints a b
  · have hg : tipGadgetScore a b w r x = 2 * (totalWeight w + 1) + tipWeight a b w x :=
      tipGadgetScore_at_tip a b w hr hsep ⟨x, ht⟩
    rw [boosted, circleScore_second_eq, hg]
    exact le_of_eq (by ac_rfl)
  · have hlt : boosted a b w r x < 2 * (totalWeight w + 1) :=
      circleScore_second_not_tip_lt a b w hw hr hsep ht
    linarith only [hlt, regularSideWeight_nonneg a b w hw x, tipWeight_nonneg a b w hw x]

theorem boost_eq (hr : 0 < r)
    (hsep : ∀ t ∈ tipPoints a b, ∀ t' ∈ tipPoints a b, t ≠ t' → 4 * r < dist t t')
    (x : Plane) (hx : tipWeight a b w x ≠ 0) :
    ‖x‖ < fence a b r ∧
      boosted a b w r x = 2 * (totalWeight w + 1) + regularSideWeight a b w x +
        tipWeight a b w x := by
  have ht : x ∈ tipPoints a b := by
    by_contra hn
    exact hx (tipWeight_eq_zero_of_not_mem a b w hn)
  constructor
  · by_contra! hf
    have h := beyond (secondCenter a b r) (secondQ a b r) hf (Sum.inr (⟨x, ht⟩, true))
    change r ^ 2 < ‖x - moveX x r‖ ^ 2 at h
    rw [norm_sq_sub_moveX_self] at h
    exact (lt_irrefl _) h
  · have hg : tipGadgetScore a b w r x = 2 * (totalWeight w + 1) + tipWeight a b w x :=
      tipGadgetScore_at_tip a b w hr hsep ⟨x, ht⟩
    rw [boosted, circleScore_second_eq, hg]
    ac_rfl

end
end Lumii.OneCall
