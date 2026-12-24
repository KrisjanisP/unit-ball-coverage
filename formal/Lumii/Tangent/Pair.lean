import Lumii.OneCall.Enclose

/-!
Use the closed inside of one circle and the closed outside of another.
Both have the original weight. The two sides overlap only at the tip.
-/

open Lumii.SphereChart Lumii.CapTransfer

namespace Lumii.Tangent
noncomputable section
open scoped Classical

def pair (t : Plane) (r w : ℝ) (x : Plane) : ℝ :=
  (if ‖x - moveX t (r/2)‖ ^ 2 ≤ (r/2) ^ 2 then w else 0) +
  (if r ^ 2 ≤ ‖x - moveX t r‖ ^ 2 then w else 0)

private theorem difference (t x : Plane) (r : ℝ) :
    2 * (‖x - moveX t (r / 2)‖ ^ 2 - (r / 2) ^ 2) -
      (‖x - moveX t r‖ ^ 2 - r ^ 2) = ‖x - t‖ ^ 2 := by
  rw [norm_sq_sub_moveX, norm_sq_sub_moveX, norm_sq_plane]
  simp only [PiLp.sub_apply]
  ring

theorem pair_le (t : Plane) (r w : ℝ) (x : Plane) (hw : 0 ≤ w) :
    pair t r w x ≤ w + if t = x then w else 0 := by
  have h : 0 ≤ if t = x then w else 0 := by
    split
    · exact hw
    · exact le_rfl
  unfold pair
  by_cases hin : ‖x - moveX t (r / 2)‖ ^ 2 ≤ (r / 2) ^ 2
  · by_cases hout : r ^ 2 ≤ ‖x - moveX t r‖ ^ 2
    · have hsq : ‖x - t‖ ^ 2 = 0 := by linarith [difference t x r, sq_nonneg ‖x - t‖]
      have htx : t = x := (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm
      rw [ite_eq_left hin, ite_eq_left hout, ite_eq_left htx]
    · rw [ite_eq_left hin, ite_eq_right hout]
      linarith
  · rw [ite_eq_right hin]
    split <;> linarith

theorem pair_beyond (t : Plane) (r w : ℝ) (x : Plane)
    (h : r ^ 2 < ‖x - moveX t r‖ ^ 2) : pair t r w x = w ∧ t ≠ x := by
  have hin : ¬ ‖x - moveX t (r / 2)‖ ^ 2 ≤ (r / 2) ^ 2 := by
    linarith [difference t x r, sq_nonneg ‖x - t‖]
  constructor
  · rw [pair, ite_eq_right hin, ite_eq_left h.le, zero_add]
  · rintro rfl
    rw [norm_sq_sub_moveX_self] at h
    exact lt_irrefl _ h

theorem pair_exact (t : Plane) (r w : ℝ) (x : Plane) (hr : 0 < r)
    (h : t = x ∨ 4*r < dist x t) : pair t r w x = w + if t = x then w else 0 := by
  rcases h with rfl | hfar
  · rw [pair, norm_sq_sub_moveX_self, norm_sq_sub_moveX_self,
      ite_eq_left le_rfl, ite_eq_left le_rfl, ite_eq_left rfl]
  · have hgt : r ^ 2 < ‖x - moveX t r‖ ^ 2 := by
      refine lt_of_not_ge fun hle => ?_
      have hd : dist x t ≤ 2 * r := dist_le_two_mul_of_mem_moveX t x rfl hr.le hle
      linarith
    obtain ⟨hval, hne⟩ := pair_beyond t r w x hgt
    rw [hval, ite_eq_right hne, add_zero]

end
end Lumii.Tangent
