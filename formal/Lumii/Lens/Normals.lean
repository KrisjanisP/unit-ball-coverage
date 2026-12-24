import Mathlib
import Lumii.Lens.Shift

/-! Integer normals and squared lengths relative to the last coordinate. -/

namespace Lumii.Lens

open Finset
open scoped InnerProductSpace

noncomputable section

def normal {D : ℕ} (τ : ℕ) (p : Fin D → ℤ) : Fin D → ℤ := shift D τ - p

def vec {D : ℕ} (a : Fin D → ℤ) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun j => (a j : ℝ))

def lastCoord {D : ℕ} (hd : 2 ≤ D) (a : Fin D → ℤ) : ℤ := a ⟨D-1, by omega⟩

def normSq {D : ℕ} (a : Fin D → ℤ) : ℤ := ∑ j, (a j)^2

def xi {D : ℕ} (hd : 2 ≤ D) (a : Fin D → ℤ) : ℚ :=
  (normSq a : ℚ) / (lastCoord hd a : ℚ)^2 - 1

theorem vec_norm_sq {D : ℕ} (a : Fin D → ℤ) : ‖vec a‖^2 = (normSq a : ℝ) := by
  simp [EuclideanSpace.real_norm_sq_eq, vec, normSq]

theorem vec_inner {D : ℕ} (a : Fin D → ℤ) (x : Fin D → ℝ) :
    ⟪vec a, WithLp.toLp 2 x⟫_ℝ = ∑ j, (a j : ℝ) * x j := by
  simp only [PiLp.inner_apply, vec, Real.inner_apply]

private theorem off_axis_bounds {D : ℕ} (a : Fin D → ℤ) (k : Fin D) {r : ℝ}
    (ha : ∀ j, j ≠ k → |(a j : ℝ)| ≤ r) :
    0 ≤ (normSq a : ℝ) - (a k : ℝ)^2 ∧
      (normSq a : ℝ) - (a k : ℝ)^2 ≤ (D : ℝ) * r^2 := by
  have he : (normSq a : ℝ) - (a k : ℝ)^2 =
      ∑ j ∈ univ.erase k, (a j : ℝ)^2 := by
    rw [sub_eq_iff_eq_add, sum_erase_add _ _ (mem_univ k)]
    simp [normSq]
  rw [he]
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩
  calc
    _ ≤ #(univ.erase k) • r^2 := by
      apply sum_le_card_nsmul
      intro j hj
      exact sq_le_sq.mpr ((ha j (mem_erase.mp hj).1).trans (le_abs_self _))
    _ ≤ (D : ℝ) * r^2 := by
      rw [nsmul_eq_mul]
      have hcard : #(univ.erase k) ≤ D := by simp
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

/-- The shift makes each normal nearly parallel to the last coordinate axis. -/
theorem normal_bounds {D τ U : ℕ} (hd : 2 ≤ D) (ht : 32*(D+1)*U ≤ τ) (hU : 2 ≤ U)
    (p : Fin D → ℤ) (hp : ∀ j, |p j| ≤ (U : ℤ)) :
    let a := normal τ p
    let d : ℝ := lastCoord hd a
    let ξ : ℝ := xi hd a
    (∀ j, |(a j : ℝ)| ≤ 2*(τ:ℝ)^D) ∧ 1 ≤ d ∧ d ≤ 2*(τ:ℝ)^D ∧
      0 ≤ ξ ∧ ξ ≤ 1/(τ:ℝ) ∧ ‖vec a‖^2 = d^2 * (1+ξ) := by
  intro a d ξ
  have huτ := (Nat.mul_le_mul_right U (show 2 ≤ 32*(D+1) by omega)).trans ht
  have hdτ : 16 * (D : ℝ) ≤ τ := by
    have := (Nat.mul_le_mul_left (32*(D+1)) hU).trans ht
    exact_mod_cast (show 16*D ≤ τ by omega)
  have hu : (2 : ℝ) ≤ U := by exact_mod_cast hU
  have hut : 2 * (U : ℝ) ≤ τ := by exact_mod_cast huτ
  have ht1 : 1 ≤ (τ : ℝ) := by linarith
  have ht0 : 0 < (τ : ℝ) := by linarith
  have hp' (j : Fin D) : |(p j : ℝ)| ≤ U := by exact_mod_cast hp j
  have ha (j : Fin D) : (a j : ℝ) = (τ : ℝ)^(j.val+1) - p j := by
    simp [a, normal, shift]
  have hcoord (j : Fin D) (n : ℕ) (hj : j.val+1 ≤ n) : |(a j : ℝ)| ≤ 2*(τ:ℝ)^n := by
    rw [ha]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ (τ:ℝ)^(j.val+1))]
    linarith only [hp' j, hu, hut, le_self_pow₀ ht1 (show n ≠ 0 by omega),
      pow_le_pow_right₀ ht1 hj]
  have hmax (j : Fin D) := hcoord j D j.isLt
  let k : Fin D := ⟨D-1, by omega⟩
  have he : d = (τ:ℝ)^D - p k := by
    change (a k : ℝ) = _
    rw [ha, show k.val+1 = D by dsimp [k]; omega]
  have hhalf : (τ:ℝ)^D / 2 ≤ d := by
    linarith only [he, (abs_le.mp (hp' k)).2, hut, le_self_pow₀ ht1 (show D ≠ 0 by omega)]
  have hd1 : 1 ≤ d := by
    linarith only [hu, hut, hhalf, le_self_pow₀ ht1 (show D ≠ 0 by omega)]
  have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd1
  refine ⟨hmax, hd1, (le_abs_self _).trans (hmax k), ?_⟩
  have hoff (j : Fin D) (hj : j ≠ k) : |(a j : ℝ)| ≤ 2*(τ:ℝ)^(D-1) := by
    apply hcoord
    have hne : j.val ≠ D-1 := (Fin.ne_iff_vne j k).mp hj
    omega
  obtain ⟨hlo, hhi⟩ := off_axis_bounds a k hoff
  have hξ : ξ = (normSq a : ℝ) / d^2 - 1 := by
    simp [ξ, xi, d]
  rw [hξ]
  have hd2 : 0 < d^2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [div_sub_one hd2.ne']
    exact div_nonneg hlo hd2.le
  · rw [div_sub_one hd2.ne', div_le_div_iff₀ hd2 ht0, one_mul]
    calc
      _ ≤ (D : ℝ) * (2*(τ:ℝ)^(D-1))^2 * τ := mul_le_mul_of_nonneg_right hhi ht0.le
      _ = 16 * (D : ℝ) * ((τ:ℝ) * ((τ:ℝ)^(D-1))^2 / 4) := by ring
      _ ≤ (τ : ℝ) * ((τ:ℝ) * ((τ:ℝ)^(D-1))^2 / 4) :=
        mul_le_mul_of_nonneg_right hdτ (by positivity)
      _ = ((τ:ℝ)^D / 2)^2 := by
        rw [show (τ:ℝ)^D = (τ:ℝ)^(D-1)*τ by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
        ring
      _ ≤ d^2 := (sq_le_sq₀ (by positivity) hd0.le).mpr hhalf
  · rw [vec_norm_sq, add_sub_cancel, mul_div_cancel₀ _ hd2.ne']

end

end Lumii.Lens
