import Lumii.CapTransfer

/-! Outside a computable disk, all the circles contribute their exterior weights. -/

open Lumii.SphereChart Lumii.CapTransfer

namespace Lumii.OneCall

noncomputable section

def bound {I : Type} [Fintype I] (c : I → Plane) (q : I → ℝ) : ℝ :=
  1 + ∑ i, (‖c i‖ + Real.sqrt (q i))

theorem bound_pos {I : Type} [Fintype I] (c : I → Plane) (q : I → ℝ) :
    0 < bound c q := by
  unfold bound
  have hsum : 0 ≤ ∑ i, (‖c i‖ + Real.sqrt (q i)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg (c i)) (Real.sqrt_nonneg (q i))
  linarith

theorem beyond {I : Type} [Fintype I] (c : I → Plane) (q : I → ℝ) {x : Plane}
    (h : bound c q ≤ ‖x‖) (i : I) : q i < ‖x - c i‖ ^ 2 := by
  unfold bound at h
  have hsingle : ‖c i‖ + Real.sqrt (q i) ≤ ∑ j, (‖c j‖ + Real.sqrt (q j)) :=
    Finset.single_le_sum
      (f := fun j => ‖c j‖ + Real.sqrt (q j))
      (fun j _ => add_nonneg (norm_nonneg (c j)) (Real.sqrt_nonneg (q j)))
      (Finset.mem_univ i)
  have hnorm : ‖x‖ - ‖c i‖ ≤ ‖x - c i‖ := norm_sub_norm_le x (c i)
  have hlt : Real.sqrt (q i) < ‖x - c i‖ := by linarith
  exact Real.lt_sq_of_sqrt_lt hlt

theorem exterior {I : Type} [Fintype I] (c : I → Plane) (q w u : I → ℝ) {x : Plane}
    (h : ∀ i, q i < ‖x - c i‖ ^ 2) : circleScore c q w u x = ∑ i, u i := by
  classical
  unfold circleScore
  apply Finset.sum_congr rfl
  intro i _
  simp [(h i).not_ge, (h i).le]

def offset (d : ℝ) : Plane :=
  WithLp.toLp 2 ![3 * d, 0]

theorem offset_far {d : ℝ} (hd : 0 < d) : 2 * d < ‖offset d‖ := by
  have hsq : ‖offset d‖ ^ 2 = (3 * d) ^ 2 := by
    rw [norm_sq_plane]
    simp [offset]
  have h3d : 0 ≤ 3 * d := by linarith
  have hnorm : ‖offset d‖ = 3 * d := by
    rw [← Real.sqrt_sq (norm_nonneg (offset d)), hsq, Real.sqrt_sq h3d]
  linarith

end
end Lumii.OneCall
