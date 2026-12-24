import Lumii.Lens.Normals
import Lumii.Lens.Scale
import Lumii.Lens.Newton
import Lumii.Lens.Geometry

/-! Rational coordinates for the two sites of each pair and their geometric bounds. -/

namespace Lumii.Lens

open scoped InnerProductSpace

noncomputable section

def radius (D U : ℕ) : ℚ :=
  let B : ℚ := reachScale D U
  B^4 + B^2 / B^4

def displacement {D : ℕ} (hd : 2 ≤ D) (U : ℕ) (a : Fin D → ℤ) : ℚ :=
  (reachScale D U : ℚ)^4 * newton (xi hd a) (steps D) / (lastCoord hd a : ℚ)

def foot {D : ℕ} (a : Fin D → ℤ) := (‖vec a‖^2)⁻¹ • vec a

def site {D : ℕ} (hd : 2 ≤ D) (U : ℕ) (p : Fin D → ℤ) (s : Bool) : Fin D → ℚ :=
  let a := normal (base D U) p
  fun j => (((normSq a : ℚ)⁻¹ + (if s then displacement hd U a else -displacement hd U a)) /
    radius D U) * a j

theorem site_cast {D : ℕ} (hd : 2 ≤ D) (U : ℕ) (p : Fin D → ℤ) (s : Bool) :
    let a := normal (base D U) p
    WithLp.toLp 2 (fun j => (site hd U p s j : ℝ)) =
      endpoint (radius D U : ℝ) (foot a) (vec a) (displacement hd U a : ℝ) s := by
  intro a
  rw [endpoint, foot, vec_norm_sq, ← add_smul, smul_smul]
  ext j
  cases s <;> simp [site, a, vec, div_eq_mul_inv, mul_comm]

private theorem radius_cast (D U : ℕ) :
    (radius D U : ℝ) = (reachScale D U : ℝ)^4 +
      (reachScale D U : ℝ)^2 / (reachScale D U : ℝ)^4 := by
  simp [radius]

theorem radius_pos {D U : ℕ} (hd : 2 ≤ D) (hU : 2 ≤ U) : 0 < (radius D U : ℝ) := by
  have hB : 2 ≤ reachScale D U := (scale_bounds hd hU).2.2.2.1
  rw [radius_cast]
  positivity

theorem site_bounds {D U : ℕ} (hd : 2 ≤ D) (hU : 2 ≤ U) (p : Fin D → ℤ)
    (hp : ∀ j, |p j| ≤ (U : ℤ)) :
    let a := normal (base D U) p
    let α : ℝ := 2 * (base D U : ℝ)^D
    let l : ℝ := displacement hd U a
    let δ := (radius D U : ℝ)^2 - l^2 * ‖vec a‖^2
    (∀ j, |(a j : ℝ)| ≤ α) ∧ ⟪vec a, foot a⟫_ℝ = 1 ∧ ‖foot a‖ ≤ 1 ∧
      0 < l ∧ 1 < l * ‖vec a‖^2 ∧ (reachScale D U : ℝ)^2 ≤ δ ∧
      δ / (2 * l) < 1 / (((D+1).factorial : ℝ) * α^D) := by
  intro a α l δ
  obtain ⟨ht, _, hτ, hB, _, hn, hsteps, hsmall⟩ := scale_bounds hd hU
  obtain ⟨ha, hd1, hdα, hξ, hξτ, hz⟩ := normal_bounds hd ht hU p hp
  have hB2 : 2 ≤ (reachScale D U : ℝ) := by exact_mod_cast hB
  have hB1 : 1 < (reachScale D U : ℝ) := one_lt_two.trans_le hB2
  have hL : 1 ≤ (reachScale D U : ℝ)^4 := one_le_pow₀ hB1.le
  obtain ⟨hg, h0, hE⟩ := newton_bounds hξ hξτ (by exact_mod_cast hτ) hn hL hsteps
  have hl : l = (reachScale D U : ℝ)^4 * (newton (xi hd a) (steps D) : ℝ) /
      (lastCoord hd a : ℝ) := by simp [l, displacement]
  have hd0 := zero_lt_one.trans_le hd1
  obtain ⟨_, hl0, hδ, _, hwidth⟩ := lens_bounds (δ := δ) hB1 rfl (radius_cast D U)
    hd0 hdα hg hz hl rfl h0 hE
  have hnorm : 1 ≤ ‖vec a‖ := by
    apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
    rw [one_pow, hz]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) (le_add_of_nonneg_right hξ)
  have hnorm2 := zero_lt_one.trans_le (one_le_pow₀ hnorm (n := 2))
  refine ⟨ha, ?_, ?_, hl0, one_lt_scale_mul_norm_sq hB2 rfl hd1 hg hξ hz hl, ?_,
    width_lt ?_ hsmall hwidth⟩
  · rw [foot, real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_cancel₀ hnorm2.ne']
  · rw [foot, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm2),
      inv_mul_le_iff₀ hnorm2, mul_one]
    exact le_self_pow₀ hnorm (by decide)
  · linarith only [hδ, sq_nonneg (reachScale D U : ℝ)]
  · have hα : 0 < α := hd0.trans_le hdα
    exact mul_pos (by exact_mod_cast Nat.factorial_pos (D+1)) (pow_pos hα D)

end

end Lumii.Lens
