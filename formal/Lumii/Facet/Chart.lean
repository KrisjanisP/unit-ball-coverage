import Lumii.Facet.Disks

/-! Clockwise charts for the two arcs of the unit circle between the anchors. -/

namespace Lumii.Facet

open Lumii.SphereChart

noncomputable section

def ray (s : ℝ) : Plane := pt ((1-s^2)/(1+s^2)) ((-2*s)/(1+s^2))

def span : ℝ := Real.sqrt 799

def anchor (b : Bool) : Plane :=
  pt (-399/400) (if b then Real.sqrt 799/400 else -(Real.sqrt 799/400))

theorem norm_ray (s : ℝ) : ‖ray s‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1), norm_sq_plane]
  simp only [ray, pt_zero, pt_one]
  field_simp
  ring

theorem continuous_ray : Continuous ray := by
  unfold ray pt
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi ?_)
  intro i
  fin_cases i <;> simp <;> fun_prop (disch := intro s; positivity)

theorem ray_injective : Function.Injective ray := by
  apply Function.LeftInverse.injective (g := fun u : Plane => -u 1 / (1 + u 0))
  intro s
  have hd : 1 + ray s 0 = 2 / (1 + s ^ 2) := by
    rw [ray, pt_zero]
    field_simp
    ring
  change -ray s 1 / (1 + ray s 0) = s
  rw [hd, ray, pt_one]
  field_simp

theorem ray_clockwise {s t : ℝ} (hst : s < t) (h : 0 < 1 + s*t) :
    ray s 0 * ray t 1 - ray s 1 * ray t 0 < 0 := by
  calc
    _ = -(2 * (t - s) * (1 + s*t)) / ((1 + s^2) * (1 + t^2)) := by
      simp only [ray, pt_zero, pt_one]
      field_simp
      ring
    _ < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos
      (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hst)) h)) (by positivity)

private theorem ray_inverse {u : Plane} (hu : ‖u‖ = 1) (hx : -1 < u 0) :
    ray (-u 1 / (1 + u 0)) = u := by
  have hpos : 0 < 1 + u 0 := by linarith
  have hs := norm_sq_plane u
  rw [hu] at hs
  have hd : 1 + (-u 1 / (1 + u 0)) ^ 2 = 2 / (1 + u 0) := by
    field_simp
    nlinarith only [hs]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [ray, hd] <;> field_simp
  nlinarith only [hs]

private theorem ray_image_of {I : Set ℝ} (p : ℝ → Prop) (hp : ∀ x, p x → -1 < x)
    (hI : ∀ s, s ∈ I ↔ p (ray s 0)) :
    ray '' I = {u : Plane | ‖u‖ = 1 ∧ p (u 0)} := by
  ext u
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨norm_ray s, (hI s).mp hs⟩
  · rintro ⟨hu, hx⟩
    have he := ray_inverse hu (hp _ hx)
    refine ⟨_, ?_, he⟩
    rwa [hI, he]

theorem span_pos : 0 < span := by
  unfold span
  positivity

private theorem span_sq : span ^ 2 = 799 := Real.sq_sqrt (by norm_num)

theorem ray_image :
    ray '' Set.Icc (-span) span = {u : Plane | ‖u‖ = 1 ∧ -399/400 ≤ u 0} := by
  apply ray_image_of (fun x => -399/400 ≤ x) (by intro x hx; linarith)
  intro s
  rw [Set.mem_Icc, ← abs_le, ← abs_of_pos span_pos, ← sq_le_sq, span_sq, ray, pt_zero,
    le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem ray_image_open :
    ray '' Set.Ioo (-span) span = {u : Plane | ‖u‖ = 1 ∧ -399/400 < u 0} := by
  apply ray_image_of (fun x => -399/400 < x) (by intro x hx; linarith)
  intro s
  rw [Set.mem_Ioo, ← abs_lt, ← abs_of_pos span_pos, ← sq_lt_sq, span_sq, ray, pt_zero,
    lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem ray_start : ray (-span) = anchor true := by
  rw [ray, neg_sq, span_sq]
  norm_num [anchor, span]
  congr 1
  ring

theorem ray_finish : ray span = anchor false := by
  rw [ray, span_sq]
  norm_num [anchor, span]
  congr 1
  ring

private theorem dist_added_sq {u : Plane} (hu : ‖u‖ = 1) :
    dist u added ^ 2 = 1 + (399/100) * (u 0 + 399/400) := by
  have hs := norm_sq_plane u
  rw [hu] at hs
  rw [dist_eq_norm, norm_sq_plane]
  simp only [PiLp.sub_apply, added, pt_zero, pt_one, sub_zero]
  nlinarith only [hs]

theorem added_iff {u : Plane} (hu : ‖u‖ = 1) : dist u added ≤ 1 ↔ u 0 ≤ -399/400 := by
  rw [← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1), dist_added_sq hu]
  constructor <;> intro h <;> linarith

theorem added_strict_iff {u : Plane} (hu : ‖u‖ = 1) : dist u added < 1 ↔ u 0 < -399/400 := by
  rw [← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1), dist_added_sq hu]
  constructor <;> intro h <;> linarith

theorem anchor_spec (b : Bool) : ‖anchor b‖ = 1 ∧ dist (anchor b) added = 1 := by
  rw [anchors_iff]
  cases b <;> simp [anchor]

theorem base_image :
    (fun s => -ray s) '' Set.Icc (-span⁻¹) span⁻¹ =
      {u : Plane | ‖u‖ = 1 ∧ u 0 ≤ -399/400} := by
  have hi : ray '' Set.Icc (-span⁻¹) span⁻¹ = {u : Plane | ‖u‖ = 1 ∧ 399/400 ≤ u 0} := by
    apply ray_image_of (fun x => 399/400 ≤ x) (by intro x hx; linarith)
    intro s
    rw [Set.mem_Icc, ← abs_le, ← abs_of_pos (inv_pos.mpr span_pos), ← sq_le_sq, inv_pow,
      span_sq, ray, pt_zero, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  ext u
  change (∃ s ∈ Set.Icc (-span⁻¹) span⁻¹, -ray s = u) ↔ _
  simp_rw [neg_eq_iff_eq_neg]
  change -u ∈ ray '' Set.Icc (-span⁻¹) span⁻¹ ↔ _
  rw [hi]
  simp only [Set.mem_ofPred_eq, norm_neg, PiLp.neg_apply, le_neg, neg_div]

private theorem neg_ray_inv {s : ℝ} (hs : s ≠ 0) : -ray s⁻¹ = ray (-s) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [ray] <;> field_simp <;> ring

theorem base_start : -ray (-span⁻¹) = anchor false := by
  rw [neg_inv, neg_ray_inv (neg_ne_zero.mpr span_pos.ne'), neg_neg, ray_finish]

theorem base_finish : -ray span⁻¹ = anchor true := by
  rw [neg_ray_inv span_pos.ne', ray_start]

end
end Lumii.Facet
