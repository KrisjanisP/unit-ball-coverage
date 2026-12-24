import Lumii.Driver.PolarVotes

/-! Row-major vote orientation and polar correction of a nonorthogonal input. -/

open Lumii.Driver.Consensus Lumii.SphereChart Matrix

namespace MaxCover.PolarSpec
noncomputable section

def quarterTurn : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

def source : Space := WithLp.toLp 2 ![(1 : ℝ), 0, 0]

def target : Space := WithLp.toLp 2 ![(0 : ℝ), 1, 0]

theorem quarter_turn_action : act (matrixRows quarterTurn) source = target := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    norm_num [act_matrixRows, quarterTurn, source, target, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

theorem quarter_turn_vote :
    vote (matrixRows quarterTurn) (fun _ : Fin 1 => source) (fun _ => target) 0 = 0 := by
  simp [vote, quarter_turn_action]

theorem transpose_quarter_turn_vote :
    vote (matrixRows quarterTurn.transpose) (fun _ : Fin 1 => source) (fun _ => target) 0 =
      WithLp.toLp 2 ![(0 : ℝ), 2, 0] := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    norm_num [vote, act_matrixRows, quarterTurn, source, target, PiLp.sub_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The first column of `quarterTurn` is scaled by the exact decimal `1 + 10⁻¹⁵`. -/
def perturbedTurn : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1 + 1 / 10 ^ 15, 0, 0; 0, 0, 1]

theorem perturbed_turn_polar_vote :
    0 < perturbedTurn.det ∧
      (0 < ∑ i, ∑ j, ((perturbedTurn.transpose * perturbedTurn - 1) i j) ^ 2) ∧
      (∑ i, ∑ j, ((perturbedTurn.transpose * perturbedTurn - 1) i j) ^ 2) <
        (1 : ℝ) / 10 ^ 26 ∧
      source ≠ 0 ∧
      ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R.transpose * R = 1 ∧ R.det = 1 ∧
        Isometry (act (matrixRows R)) ∧
        dist (vote (matrixRows perturbedTurn) (fun _ : Fin 1 => source) (fun _ => target) 0)
          (vote (matrixRows R) (fun _ : Fin 1 => source) (fun _ => target) 0) < (1 : ℝ) / 10 ^ 11 := by
  have hdet : 0 < perturbedTurn.det := by
    norm_num [Matrix.det_fin_three, perturbedTurn]
  have hdefect :
      (0 < ∑ i, ∑ j, ((perturbedTurn.transpose * perturbedTurn - 1) i j) ^ 2) ∧
        (∑ i, ∑ j, ((perturbedTurn.transpose * perturbedTurn - 1) i j) ^ 2) <
          (1 : ℝ) / 10 ^ 26 := by
    norm_num [perturbedTurn, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  have hsource : source ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : Space => x 0) h
    norm_num [source] at h0
  have hnorm : ‖source‖ < 100 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq]
    norm_num [source, Fin.sum_univ_three]
  have hsmall : (∑ i, ∑ j, ((perturbedTurn.transpose * perturbedTurn - 1) i j) ^ 2) <
      ((1 : ℝ) / 10 ^ 13) ^ 2 := by
    convert hdefect.2 using 1
    norm_num
  obtain ⟨R, _, hR, hRdet, _, _, _, hiso, hclose⟩ :=
    polar_votes perturbedTurn hdet hsmall
  exact ⟨hdet, hdefect.1, hdefect.2, hsource, R, hR, hRdet, hiso,
    hclose 1 (fun _ => source) (fun _ => target) (fun _ => hnorm) 0⟩

end
end MaxCover.PolarSpec
