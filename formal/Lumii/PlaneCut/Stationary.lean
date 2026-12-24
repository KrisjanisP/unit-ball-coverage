import Lumii.PlaneCut.Edges

/-! Extrema on straight sides and in the interior, and the branch root guard. -/

open Set Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut
noncomputable section

theorem vertical_stationary {z : Plane} {x t : ℝ}
    (he : IsLocalExtr (fun y => ‖point x y - z‖ ^ 2) t) : t = z 1 := by
  have hd : HasDerivAt (fun y : ℝ => ‖point x y - z‖ ^ 2)
      (2 * (t - z 1)) t := by
    have h := (hasDerivAt_const t ((x - z 0)^2)).add
      (((hasDerivAt_id t).sub (hasDerivAt_const t (z 1))).pow 2)
    convert h using 1 <;>
      simp [norm_sq_plane, point, funext_iff, Pi.add_apply, Pi.sub_apply,
        Pi.pow_apply, id_eq]
  have hz := he.hasDerivAt_eq_zero hd
  linarith

theorem horizontal_stationary {z : Plane} {y t : ℝ}
    (he : IsLocalExtr (fun x => ‖point x y - z‖ ^ 2) t) : t = z 0 := by
  have hd : HasDerivAt (fun x : ℝ => ‖point x y - z‖ ^ 2)
      (2 * (t - z 0)) t := by
    have h := (((hasDerivAt_id t).sub (hasDerivAt_const t (z 0))).pow 2).add
      (hasDerivAt_const t ((y - z 1)^2))
    convert h using 1 <;>
      simp [norm_sq_plane, point, funext_iff, Pi.add_apply, Pi.sub_apply,
        Pi.pow_apply, id_eq]
  have hz := he.hasDerivAt_eq_zero hd
  linarith

theorem interior_stationary {z x : Plane}
    (he : IsLocalExtr (fun y => ‖y - z‖ ^ 2) x) : x = z := by
  have hp : point (x 0) (x 1) = x := by
    ext i
    fin_cases i <;> simp [point]
  have hv : IsLocalExtr (fun y => ‖point (x 0) y - z‖ ^ 2) (x 1) := by
    have hc : ContinuousAt (point (x 0)) (x 1) := by
      unfold point
      fun_prop
    have he' : IsLocalExtr (fun y => ‖y - z‖ ^ 2) (point (x 0) (x 1)) := by
      simpa only [hp] using he
    exact he'.comp_continuous hc
  have hh : IsLocalExtr (fun y => ‖point y (x 1) - z‖ ^ 2) (x 0) := by
    have hc : ContinuousAt (fun y => point y (x 1)) (x 0) := by
      unfold point
      fun_prop
    have he' : IsLocalExtr (fun y => ‖y - z‖ ^ 2) (point (x 0) (x 1)) := by
      simpa only [hp] using he
    exact IsLocalExtr.comp_continuous (g := fun y => point y (x 1)) he' hc
  ext i
  fin_cases i
  · exact horizontal_stationary hh
  · exact vertical_stationary hv

theorem branch_positive {s : Plane × ℝ} {a b t : ℝ}
    (h : ∀ u ∈ Icc a b, 0 ≤ s.2 - (u - s.1 0)^2)
    (ht : t ∈ Ioo a b) : 0 < s.2 - (t - s.1 0)^2 := by
  rcases ht with ⟨hat, htb⟩
  by_cases hc : t ≤ s.1 0
  · have ha := h a ⟨le_rfl, le_of_lt (lt_trans hat htb)⟩
    have hp : 0 < (t - a) * (2 * s.1 0 - a - t) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  · have hb := h b ⟨le_of_lt (lt_trans hat htb), le_rfl⟩
    have hp : 0 < (b - t) * (b + t - 2 * s.1 0) :=
      mul_pos (by linarith) (by linarith)
    nlinarith

end
end Lumii.PlaneCut
