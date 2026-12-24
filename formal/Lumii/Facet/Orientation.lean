import Lumii.Facet.Rays
import Lumii.Facet.Chart

/-! Radial contractions lie strictly to the right of short clockwise chords. -/

namespace Lumii.Facet

open Lumii.SphereChart

noncomputable section

def det2 (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

/-- The inward ray at the start of each short chord, not the entire face. -/
def RightInward (f : ℝ → Plane) : Prop :=
  ∀ s t : ℝ, s < t → 0 < 1 + s*t → ∀ r : ℝ, 0 ≤ r → r < 1 →
    r • f s ∈ region off ∧ det2 (f t - f s) (r • f s - f s) < 0

theorem one_add_mul_pos_of_near {s t : ℝ} (hst : s < t) (hnear : t < s + 1) :
    0 < 1 + s*t := by
  have h := mul_pos (sub_pos.mpr hnear) (show 0 < t + 1 - s by linarith)
  linarith only [sq_nonneg (s + t), h]

theorem RightInward.at_end {f : ℝ → Plane} (hf : RightInward f) {s t r : ℝ}
    (hst : s < t) (h : 0 < 1 + s*t) (hr : 0 ≤ r) (hr' : r < 1) :
    det2 (f t - f s) (r • f t - f s) < 0 := by
  calc
    _ = det2 (f t - f s) (r • f s - f s) := by
      simp only [det2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    _ < 0 := (hf s t hst h r hr hr').2

private theorem det2_liftRay {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : det2 u v < 0) : det2 (liftRay u) (liftRay v) < 0 := by
  have hpos (w : Plane) (hw : ‖w‖ = 1) : 0 < ‖liftRay w‖ :=
    norm_pos_iff.mpr (frontier_ne_zero off_norm_sq_gt_two (liftRay_mem hw))
  calc
    _ = det2 (‖liftRay u‖ • radial (liftRay u)) (‖liftRay v‖ • radial (liftRay v)) := by
      rw [radial, radial, smul_inv_smul₀ (hpos u hu).ne', smul_inv_smul₀ (hpos v hv).ne']
    _ = ‖liftRay u‖ * ‖liftRay v‖ * det2 u v := by
      rw [radial_liftRay hu, radial_liftRay hv]
      simp only [det2, PiLp.smul_apply, smul_eq_mul]
      ring
    _ < 0 := mul_neg_of_pos_of_neg (mul_pos (hpos u hu) (hpos v hv)) h

private theorem right_liftRay (g : ℝ → Plane) (hg : ∀ s, ‖g s‖ = 1)
    (hclock : ∀ s t : ℝ, s < t → 0 < 1 + s*t → det2 (g s) (g t) < 0) :
    RightInward (fun s => liftRay (g s)) := by
  intro s t hst h r hr hr'
  refine ⟨smul_mem_region off_norm_sq_gt_two (boundary_closed (liftRay_mem (hg s))) hr hr', ?_⟩
  calc
    _ = (1 - r) * det2 (liftRay (g s)) (liftRay (g t)) := by
      simp only [det2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    _ < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hr')
      (det2_liftRay (hg s) (hg t) (hclock s t hst h))

theorem right_walk : RightInward (fun s => liftRay (ray s)) :=
  right_liftRay ray norm_ray (fun _ _ => ray_clockwise)

theorem right_base : RightInward (fun s => liftRay (-ray s)) := by
  apply right_liftRay (fun s => -ray s) (fun s => by rw [norm_neg, norm_ray])
  intro s t hst h
  simpa only [det2, PiLp.neg_apply, neg_mul_neg] using ray_clockwise hst h

end
end Lumii.Facet
