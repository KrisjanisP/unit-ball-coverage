import Lumii.Tangent.Rows

/-! The second copy underestimates the target up to a fixed offset.
It attains equality wherever the finite singletons contribute. -/

open Lumii.SphereChart Lumii.CapTransfer Lumii.SphereDepth
open scoped Classical

namespace Lumii.Tangent
noncomputable section

variable {I : Type} [Fintype I] (a : I → Space) (b w : I → ℝ) (r : ℝ)

private theorem far_row {x : Plane} (hx : fence a b r ≤ ‖x‖) (i : I) :
    square a b r (i, true) < ‖x - baseCenter a b r (i, true)‖ ^ 2 :=
  OneCall.beyond (fun i => baseCenter a b r (i, true))
    (fun i => square a b r (i, true)) hx i

private theorem far_nonreg {x : Plane} (hx : fence a b r ≤ ‖x‖) {i : I}
    (hreg : ¬ IsRegular a b i) : r ^ 2 < ‖x - moveX (slot a b i) r‖ ^ 2 := by
  simpa [square, baseCenter, arm, hreg] using far_row a b r hx i

theorem far (x : Plane) (hx : fence a b r ≤ ‖x‖) :
    regularSideWeight a b w x = farWeight a b w ∧
      second a b w r x = farWeight a b w + total a b w ∧
      hits a b w x = 0 := by
  have hreg : regularSideWeight a b w x = farWeight a b w := by
    unfold regularSideWeight farWeight
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : IsRegular a b i
    · have hfar : radiusSq (a i) (b i) < ‖x - circleCenter (a i) (b i)‖ ^ 2 := by
        simpa [square, baseCenter, regRadiusSq, regCenter, hi] using far_row a b r hx i
      by_cases hlt : (a i) 2 < b i
      · simp [hi, hlt, side, regOutside, hfar.not_ge]
      · simp [hi, hlt, side, regOutside, hfar.le, -not_lt]
    · simp [hi]
  have hextra : extra a b w r x = total a b w := by
    unfold extra total
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : IsRegular a b i
    · rw [mass, ite_eq_right (inactive a b hi)]
      simp [pair]
    · exact (pair_beyond (slot a b i) r (mass a b w i) x (far_nonreg a b r hx hi)).1
  have hhits : hits a b w x = 0 := by
    unfold hits
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : IsRegular a b i
    · rw [mass, ite_eq_right (inactive a b hi)]
      simp
    · rw [ite_eq_right
        (pair_beyond (slot a b i) r (mass a b w i) x (far_nonreg a b r hx hi)).2]
  exact ⟨hreg, by rw [second, hreg, hextra], hhits⟩

theorem under (hw : ∀ i, 0 ≤ w i) (x : Plane) :
    second a b w r x ≤ regularSideWeight a b w x + total a b w + hits a b w x := by
  have hle : extra a b w r x ≤ total a b w + hits a b w x := by
    unfold extra total hits
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => pair_le (slot a b i) r (mass a b w i) x ?_
    unfold mass
    split
    · exact hw i
    · exact le_rfl
  rw [second, add_assoc]
  exact add_le_add_right hle _

theorem exact_at (hr : 0 < r)
    (hs : ∀ i j, slot a b i ≠ slot a b j → 4 * r < dist (slot a b i) (slot a b j))
    (x : Plane) (hx : hits a b w x ≠ 0) :
    ‖x‖ < fence a b r ∧
      second a b w r x = regularSideWeight a b w x + total a b w + hits a b w x := by
  have hlt : ‖x‖ < fence a b r :=
    lt_of_not_ge fun hge => hx (far a b w r x hge).2.2
  have hex : ∃ k : I, slot a b k = x := by
    by_contra hnone
    apply hx
    unfold hits
    apply Finset.sum_eq_zero
    intro i _
    have hne : slot a b i ≠ x := fun h => hnone ⟨i, h⟩
    rw [ite_eq_right hne]
  obtain ⟨k, hk⟩ := hex
  have hextra : extra a b w r x = total a b w + hits a b w x := by
    unfold extra total hits
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply pair_exact (slot a b i) r (mass a b w i) x hr
    by_cases hix : slot a b i = x
    · exact Or.inl hix
    · right
      rw [← hk]
      exact hs k i fun hki => hix (hki.symm.trans hk)
  exact ⟨hlt, by rw [second, hextra, ← add_assoc]⟩

end
end Lumii.Tangent
