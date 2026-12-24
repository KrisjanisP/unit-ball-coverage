import Lumii.Driver.VoteClouds

/-! Each index uniquely maximizes a linear functional in each of the
two clouds. A common scale protects all the strict inequalities. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus

def Exposed {n : ℕ} (p : Fin n → Space) : Prop :=
  ∀ i, ∃ f : Space →ₗ[ℝ] ℝ, ∀ j, i ≠ j → f (p j) < f (p i)

private noncomputable def expose {n : ℕ} (i : Fin n) : Space →ₗ[ℝ] ℝ :=
  (2 * (i.val : ℝ)) • PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 0 -
    PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 1

private lemma expose_apply {n : ℕ} (i : Fin n) (x : Space) :
    expose i x = 2 * (i.val : ℝ) * x 0 - x 1 := rfl

theorem exposed_clouds {n : ℕ} (v : Fin n → Space) :
    Exposed (source v) ∧ Exposed (target v) := by
  have hM := magnitude_pos v
  have hL : 0 < spacing v := by
    unfold spacing
    positivity
  have hgap (i j : Fin n) (hij : i ≠ j) :
      spacing v ≤ expose i (source v i) - expose i (source v j) := by
    have hs : 1 ≤ ((i.val : ℝ) - (j.val : ℝ)) ^ 2 := by
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one (index_sep hij) 2
    have heq : expose i (source v i) - expose i (source v j) =
        spacing v * ((i.val : ℝ) - (j.val : ℝ)) ^ 2 := by
      simp [expose_apply, source, curve, moment]
      ring
    rw [heq]
    exact le_mul_of_one_le_right hL.le hs
  constructor
  · intro i
    refine ⟨expose i, fun j hij => ?_⟩
    linarith only [hL, hgap i j hij]
  · intro i
    refine ⟨expose i, fun j hij => ?_⟩
    have hi : (i.val : ℝ) < n := Nat.cast_lt.mpr i.isLt
    have hbase : 1 ≤ (n : ℝ) + 1 := by simp
    have hpow : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 6 := by
      simpa only [pow_one] using pow_le_pow_right₀ hbase (by decide : 1 ≤ 6)
    have hcoeff : 4 * (i.val : ℝ) + 2 < 256 * ((n : ℝ) + 1) ^ 6 := by
      linarith only [hi, hbase, hpow]
    have hsmall : (4 * (i.val : ℝ) + 2) * magnitude v < spacing v := by
      rw [spacing, mul_right_comm (256 : ℝ) (magnitude v)]
      exact mul_lt_mul_of_pos_right hcoeff hM
    have h0i := abs_le.mp (vote_bound v i 0)
    have h0j := abs_le.mp (vote_bound v j 0)
    have h1i := abs_le.mp (vote_bound v i 1)
    have h1j := abs_le.mp (vote_bound v j 1)
    have h0 : v j 0 - v i 0 ≤ 2 * magnitude v := by linarith only [h0i.1, h0j.2]
    have h1 : v i 1 - v j 1 ≤ 2 * magnitude v := by linarith only [h1i.2, h1j.1]
    have hscaled := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 2 * (i.val : ℝ))
    have hcost : expose i (v j) - expose i (v i) ≤
        (4 * (i.val : ℝ) + 2) * magnitude v := by
      simp only [expose_apply]
      linarith only [hscaled, h1]
    simp only [target, map_add]
    linarith only [hgap i j hij, hcost, hsmall]

end Lumii.Driver.Consensus
