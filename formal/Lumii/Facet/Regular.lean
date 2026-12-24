import Lumii.Facet.Edges

/-! The seven unit rims have distinct centres, no tangencies or triple contacts,
and no pole of one rim lies on another. -/

namespace Lumii.Facet

open Lumii.SphereChart

noncomputable section

/-- The central circle has index `none`; the added circle has index `some none`. -/
def centre : Option (Option (Fin 5)) → Plane
  | none => 0
  | some i => off i

private theorem regular_off_norm (i : Option (Fin 5)) : 0 < ‖off i‖ ∧ ‖off i‖ ≠ 2 := by
  refine ⟨?_, (off_norm_lt_two i).ne⟩
  have hs := off_norm_sq_gt_two i
  by_contra! h
  rw [le_antisymm h (norm_nonneg _)] at hs
  norm_num at hs

private theorem dist_sq_coords (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane]
  simp only [PiLp.sub_apply]

private theorem regular_added (i : Fin 5) :
    0 < dist added (peripheral i) ∧ dist added (peripheral i) ≠ 2 := by
  rw [← sq_lt_sq₀ (le_refl (0 : ℝ)) dist_nonneg, ne_eq,
    ← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2), dist_sq_coords]
  fin_cases i <;> norm_num [added, peripheral]

theorem regular_pair {i j : Option (Option (Fin 5))} (h : i ≠ j) :
    0 < dist (centre i) (centre j) ∧ dist (centre i) (centre j) ≠ 2 := by
  cases i with
  | none =>
    cases j with
    | none => exact (h rfl).elim
    | some j => simpa only [centre, dist_zero_left] using regular_off_norm j
  | some i =>
    cases j with
    | none => simpa only [centre, dist_zero_right] using regular_off_norm i
    | some j =>
      cases i with
      | none =>
        cases j with
        | none => exact (h rfl).elim
        | some j => exact regular_added j
      | some i =>
        cases j with
        | none => simpa only [centre, off, dist_comm (peripheral i) added] using regular_added i
        | some j =>
          have hsep := peripheral_dist_gt_two (i := i) (j := j) (fun e => h (by rw [e]))
          exact ⟨(by norm_num : (0 : ℝ) < 2).trans hsep, hsep.ne'⟩

private theorem pole_dist_sq (x y : Plane) (t : ℝ) :
    dist (x + pt 0 t) y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 + t - y 1) ^ 2 := by
  simp only [dist_sq_coords, PiLp.add_apply, pt_zero, pt_one, add_zero]

theorem poles_free {i j : Option (Option (Fin 5))} (h : i ≠ j) :
    dist (centre i + pt 0 1) (centre j) ≠ 1 ∧
      dist (centre i + pt 0 (-1)) (centre j) ≠ 1 := by
  cases i with
  | none =>
    cases j with
    | none => exact (h rfl).elim
    | some j =>
      simp only [ne_eq, ← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1), pole_dist_sq]
      cases j with
      | none => norm_num [centre, off, added, PiLp.zero_apply]
      | some j => fin_cases j <;> norm_num [centre, off, peripheral, PiLp.zero_apply]
  | some i =>
    cases j with
    | none =>
      simpa only [centre, dist_zero_right] using
        And.intro (off_poles_outside i).1.ne' (off_poles_outside i).2.ne'
    | some j =>
      simp only [ne_eq, ← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1), pole_dist_sq]
      cases i <;> cases j
      · exact (h rfl).elim
      · rename_i j
        fin_cases j <;> norm_num [centre, off, added, peripheral]
      · rename_i i
        fin_cases i <;> norm_num [centre, off, added, peripheral]
      · rename_i i j
        fin_cases i <;> fin_cases j <;> norm_num [centre, off, peripheral] at *

private theorem two_peripheral_no_contact {i j : Fin 5} (h : i ≠ j) {x : Plane}
    (hi : dist x (peripheral i) = 1) (hj : dist x (peripheral j) = 1) : False := by
  apply (peripheral_dist_gt_two h).not_ge
  calc
    _ ≤ dist x (peripheral i) + dist x (peripheral j) := dist_triangle_left _ _ x
    _ = 2 := by rw [hi, hj]; norm_num

private theorem central_no_triple {i j : Option (Fin 5)} (h : i ≠ j) {x : Plane}
    (h0 : dist x 0 = 1) (hi : dist x (off i) = 1) (hj : dist x (off j) = 1) : False := by
  rw [dist_zero_right] at h0
  exact h (directions_disjoint h0.le hi.le hj.le)

theorem no_triple {i j k : Option (Option (Fin 5))} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (x : Plane) :
    ¬ (dist x (centre i) = 1 ∧ dist x (centre j) = 1 ∧ dist x (centre k) = 1) := by
  rintro ⟨hi, hj, hk⟩
  cases i <;> cases j <;> cases k
  · exact hij rfl
  · exact hij rfl
  · exact hik rfl
  · exact central_no_triple (fun e => hjk (congrArg some e)) hi hj hk
  · exact hjk rfl
  · exact central_no_triple (fun e => hik (congrArg some e)) hj hi hk
  · exact central_no_triple (fun e => hij (congrArg some e)) hk hi hj
  · rename_i i j k
    cases i <;> cases j <;> cases k
    · exact hij rfl
    · exact hij rfl
    · exact hik rfl
    · exact two_peripheral_no_contact (fun e => hjk (by rw [e])) hj hk
    · exact hjk rfl
    · exact two_peripheral_no_contact (fun e => hik (by rw [e])) hi hk
    · exact two_peripheral_no_contact (fun e => hij (by rw [e])) hi hj
    · exact two_peripheral_no_contact (fun e => hij (by rw [e])) hi hj

end
end Lumii.Facet
