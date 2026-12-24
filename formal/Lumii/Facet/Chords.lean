import Lumii.Facet.Walk
import Lumii.Facet.Orientation

/-! Short directed chords of the boundary walk: the origin lies on the right, and
the centre of any supporting off-centre unit circle lies on the left. -/

namespace Lumii.Facet

open Lumii.SphereChart
open scoped InnerProductSpace

private theorem det2_mul_det2 (d m n : Plane) :
    det2 d m * det2 d n = ‖d‖ ^ 2 * ⟪m, n⟫_ℝ - ⟪d, m⟫_ℝ * ⟪d, n⟫_ℝ := by
  simp [det2, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, norm_sq_plane]
  ring

/-- The centre of a unit circle is opposite the origin across a chord
when both endpoints are in the closed unit disk and the centre is far enough. -/
theorem chord_centre_left {x y p : Plane} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hp : 2 < ‖p‖ ^ 2) (hxp : dist x p = 1) (hyp : dist y p = 1)
    (hr : det2 (y - x) (0 - x) < 0) : 0 < det2 (y - x) (p - x) := by
  let d := y - x
  let m := x + y
  let n := (2 : ℝ) • p - m
  have hd : 0 < ‖d‖ := by
    apply norm_pos_iff.mpr
    change det2 d (0 - x) < 0 at hr
    intro h
    simp [h, det2] at hr
  have hxs := congrArg (fun r : ℝ => r ^ 2) hxp
  have hys := congrArg (fun r : ℝ => r ^ 2) hyp
  simp only [dist_eq_norm, norm_sub_sq_real, one_pow] at hxs hys
  have hdn : ⟪d, n⟫_ℝ = 0 := by
    simp only [d, n, m, inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm x y]
    linarith only [hxs, hys]
  have hmn : 0 < ⟪m, n⟫_ℝ := by
    have hxy := sq_nonneg ‖x - y‖
    rw [norm_sub_sq_real] at hxy
    simp only [n, m, inner_add_left, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm x y]
    linarith only [hxs, hys, hxy, hp, (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hx,
      (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hy]
  have hdm : 0 < det2 d m := by
    simp only [d, m, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply] at hr ⊢
    linarith only [hr]
  have hprod : 0 < det2 d m * det2 d n := by
    rw [det2_mul_det2, hdn, mul_zero, sub_zero]
    exact mul_pos (sq_pos_of_pos hd) hmn
  calc
    0 < det2 d n / 2 := half_pos (pos_of_mul_pos_right hprod hdm.le)
    _ = _ := by
      simp only [d, n, m, det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

variable {s t : ℝ}

/-- On either walk, radial contractions at both endpoints lie in the open
face and strictly to the right of the directed short chord. -/
theorem RightInward.short_chord {f : ℝ → Plane} (hf : RightInward f)
    (hst : s < t) (hnear : t < s + 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    (r • f s ∈ region off ∧ det2 (f t - f s) (r • f s - f s) < 0) ∧
    (r • f t ∈ region off ∧ det2 (f t - f s) (r • f t - f s) < 0) := by
  have h := one_add_mul_pos_of_near hst hnear
  refine ⟨hf s t hst h r hr hr', ?_, hf.at_end hst h hr hr'⟩
  have ht : t < t + 1/2 := by linarith
  exact (hf t _ ht (one_add_mul_pos_of_near ht (by linarith)) r hr hr').1

private theorem RightInward.origin_right {f : ℝ → Plane} (hf : RightInward f)
    (hst : s < t) (hnear : t < s + 1) : det2 (f t - f s) (0 - f s) < 0 := by
  simpa only [zero_smul] using (hf.short_chord hst hnear le_rfl zero_lt_one).1.2

theorem walk_central_right (hst : s < t) (hnear : t < s + 1) :
    det2 (walk t - walk s) (0 - walk s) < 0 :=
  right_walk.origin_right hst hnear

theorem walk_off_left (hst : s < t) (hnear : t < s + 1) {i : Option (Fin 5)}
    (hs : dist (walk s) (off i) = 1) (ht : dist (walk t) (off i) = 1) :
    0 < det2 (walk t - walk s) (off i - walk s) :=
  chord_centre_left (boundary_closed (walk_mem s)).1 (boundary_closed (walk_mem t)).1
    (off_norm_sq_gt_two i) hs ht (walk_central_right hst hnear)

theorem base_central_right (hst : s < t) (hnear : t < s + 1) :
    det2 (baseWalk t - baseWalk s) (0 - baseWalk s) < 0 :=
  right_base.origin_right hst hnear

theorem base_off_left (hst : s < t) (hnear : t < s + 1) {i : Option (Fin 5)}
    (hs : dist (baseWalk s) (off i) = 1) (ht : dist (baseWalk t) (off i) = 1) :
    0 < det2 (baseWalk t - baseWalk s) (off i - baseWalk s) :=
  chord_centre_left (boundary_closed (baseWalk_mem s)).1 (boundary_closed (baseWalk_mem t)).1
    (off_norm_sq_gt_two i) hs ht (base_central_right hst hnear)

theorem baseRange_near (hs : s ∈ baseRange) (ht : t ∈ baseRange) : t < s + 1 := by
  have h : 2 < span := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).mpr (by norm_num)
  have hi := (inv_lt_inv₀ span_pos (by norm_num : (0 : ℝ) < 2)).mpr h
  linarith only [hs.1, ht.2, hi]

theorem base_added_left (hs : s ∈ baseRange) (ht : t ∈ baseRange) (hst : s < t) :
    0 < det2 (baseWalk t - baseWalk s) (added - baseWalk s) :=
  base_off_left hst (baseRange_near hs ht) (i := none) (baseWalk_dist hs) (baseWalk_dist ht)

end Lumii.Facet
