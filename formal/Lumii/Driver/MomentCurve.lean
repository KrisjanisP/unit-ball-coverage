import Lumii.CapFrame

/-! Distinct integer labels on a scaled moment curve give a uniform
lower bound on the absolute determinant of every quadruple. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus
noncomputable section

def moment (L x : ℝ) : Space :=
  WithLp.toLp 2 ![L * x, L * x ^ 2, L * x ^ 3]

def differences {n : ℕ} (p : Fin n → Space) (i : Fin 4 → Fin n) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c => p (i r.succ) c - p (i 0) c

def curve (n : ℕ) (L : ℝ) (i : Fin n) : Space :=
  moment L (i.val : ℝ)

lemma index_sep {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    1 ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
  have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [neg_le_abs ((i.val : ℝ) - j.val)]
  · have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [le_abs_self ((i.val : ℝ) - j.val)]

private lemma det_differences_curve (n : ℕ) (L : ℝ) (i : Fin 4 → Fin n) :
    (differences (curve n L) i).det =
      L ^ 3 * (((i 1).val : ℝ) - ((i 0).val : ℝ)) * (((i 2).val : ℝ) - ((i 0).val : ℝ)) *
        (((i 3).val : ℝ) - ((i 0).val : ℝ)) * (((i 2).val : ℝ) - ((i 1).val : ℝ)) *
        (((i 3).val : ℝ) - ((i 1).val : ℝ)) * (((i 3).val : ℝ) - ((i 2).val : ℝ)) := by
  rw [Matrix.det_fin_three]
  have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp [differences, hs0, hs1, hs2, curve, moment]
  ring

theorem curve_volume {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (i : Fin 4 → Fin n)
    (hi : Function.Injective i) : L ^ 3 ≤ |(differences (curve n L) i).det| := by
  rw [det_differences_curve]
  simp only [abs_mul, abs_of_nonneg (pow_nonneg hL 3)]
  have step {x : ℝ} {a b : Fin 4} (hab : a ≠ b) (hx : L ^ 3 ≤ x) :
      L ^ 3 ≤ x * |((i a).val : ℝ) - ((i b).val : ℝ)| :=
    hx.trans (le_mul_of_one_le_right ((pow_nonneg hL 3).trans hx)
      (index_sep (fun he => hab (hi he))))
  iterate 6 refine step (by decide) ?_
  exact le_rfl

private lemma curve_coord_bounds {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (k : Fin n) (c : Fin 3) :
    0 ≤ curve n L k c ∧ curve n L k c ≤ L * ((n : ℝ) + 1) ^ 3 := by
  have hx : (k.val : ℝ) ≤ (n : ℝ) + 1 := by
    have hkn : (k.val : ℝ) < n := Nat.cast_lt.mpr k.isLt
    linarith
  have hM : 1 ≤ (n : ℝ) + 1 := by simp
  have hp (d : ℕ) (hd : d ≤ 3) : (k.val : ℝ) ^ d ≤ ((n : ℝ) + 1) ^ 3 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hx d).trans (pow_le_pow_right₀ hM hd)
  fin_cases c
  · exact ⟨mul_nonneg hL (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_left (by simpa using hp 1 (by decide)) hL⟩
  · exact ⟨mul_nonneg hL (sq_nonneg _), mul_le_mul_of_nonneg_left (hp 2 (by decide)) hL⟩
  · exact ⟨mul_nonneg hL (pow_nonneg (Nat.cast_nonneg _) 3),
      mul_le_mul_of_nonneg_left (hp 3 le_rfl) hL⟩

theorem curve_bound {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (i : Fin 4 → Fin n) (r c : Fin 3) :
    |differences (curve n L) i r c| ≤ L * ((n : ℝ) + 1) ^ 3 := by
  simp only [differences, Matrix.of_apply]
  have h1 := curve_coord_bounds hL (i r.succ) c
  have h0 := curve_coord_bounds hL (i 0) c
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end Lumii.Driver.Consensus
