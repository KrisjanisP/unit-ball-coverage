import Lumii.Driver.Matching

/-! At the separation threshold two contacts can share a label. Even
with strict separation, the prescribed and unpaired optima can differ. -/

open Lumii.Driver.Consensus Lumii.SphereChart

namespace MaxCover.MatchingSpec

noncomputable section
open scoped Classical

private def x (a : ℝ) : Space := WithLp.toLp 2 ![a, 0, 0]
private def y (a : ℝ) : Space := WithLp.toLp 2 ![0, a, 0]

private lemma dist_sq_coords (v w : Space) :
    dist v w ^ 2 = (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 + (v 2 - w 2) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply]

private def boundarySource : Fin 2 → Space := ![0, x 2]
private def boundaryTarget : Fin 2 → Space := ![0, y 2]

theorem boundary_collision :
    (∀ i j, i ≠ j → 2 ≤ dist (boundarySource i) (boundarySource j)) ∧
    (∀ i j, i ≠ j → 2 ≤ dist (boundaryTarget i) (boundaryTarget j)) ∧
    (0, 0) ∈ contacts boundarySource boundaryTarget (y 1) ∧
    (0, 1) ∈ contacts boundarySource boundaryTarget (y 1) ∧
    ¬ MatchingAt boundarySource boundaryTarget (y 1)
        (contacts boundarySource boundaryTarget (y 1)) := by
  have h0 : (0, 0) ∈ contacts boundarySource boundaryTarget (y 1) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change dist (y 1) ((0 : Space) - 0) ≤ 1
    rw [← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1), dist_sq_coords]
    norm_num [y]
  have h1 : (0, 1) ∈ contacts boundarySource boundaryTarget (y 1) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change dist (y 1) (y 2 - 0) ≤ 1
    rw [← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1), dist_sq_coords]
    norm_num [y]
  refine ⟨?_, ?_, h0, h1, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | rw [← sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) dist_nonneg, dist_sq_coords]
      norm_num [boundarySource, x]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | rw [← sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) dist_nonneg, dist_sq_coords]
      norm_num [boundaryTarget, y]
  · intro h
    exact (by decide : (0, 0) ≠ ((0, 1) : Fin 2 × Fin 2)) (h.1 h0 h1 rfl)

private def swapSource : Fin 2 → Space := ![0, x 10]
private def swapTarget : Fin 2 → Space := ![x 10, 0]

theorem crossed_beats_prescribed :
    Separated swapSource ∧ Separated swapTarget ∧
    MatchingOpt swapSource swapTarget 2 ∧
    (∀ t, (matched swapSource swapTarget t).length ≤ 1) ∧
    (∃ t, (matched swapSource swapTarget t).length = 1) := by
  have incompatible (t : Space)
      (h0 : ‖swapSource 0 + t - swapTarget 0‖ ≤ 1)
      (h1 : ‖swapSource 1 + t - swapTarget 1‖ ≤ 1) : False := by
    have hc := contacts_close
      ((mem_contacts swapSource swapTarget t (0, 0)).mpr h0)
      ((mem_contacts swapSource swapTarget t (1, 1)).mpr h1)
    change dist (x 10 - 0) (0 - x 10) ≤ 2 at hc
    rw [← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2), dist_sq_coords] at hc
    norm_num [x, PiLp.sub_apply] at hc
  have hRange : List.finRange 2 = [0, 1] := by decide
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 2) dist_nonneg, dist_sq_coords]
      norm_num [swapSource, x]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 2) dist_nonneg, dist_sq_coords]
      norm_num [swapTarget, x]
  · let J : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
    have casesJ : ∀ e ∈ J, e = (0, 1) ∨ e = (1, 0) := by
      intro e he
      simpa [J] using he
    refine ⟨0, J, ⟨?_, ?_, ?_⟩, by decide⟩
    · intro e he f hf h
      rcases casesJ e he with rfl | rfl <;> rcases casesJ f hf with rfl | rfl <;>
        revert h <;> decide
    · intro e he f hf h
      rcases casesJ e he with rfl | rfl <;> rcases casesJ f hf with rfl | rfl <;>
        revert h <;> decide
    · intro e he
      rcases casesJ e he with rfl | rfl <;> simp [swapSource, swapTarget]
  · intro t J h
    simpa only [Finset.card_image_of_injOn h.1, Fintype.card_fin] using
      (Finset.card_le_univ (J.image Prod.fst))
  · intro t
    by_cases h0 : ‖swapSource 0 + t - swapTarget 0‖ ≤ 1 <;>
      by_cases h1 : ‖swapSource 1 + t - swapTarget 1‖ ≤ 1
    · exact (incompatible t h0 h1).elim
    all_goals simp [matched, hRange, h0, h1]
  · have h0 : ‖swapSource 0 + x 10 - swapTarget 0‖ ≤ 1 := by simp [swapSource, swapTarget]
    have h1 : ¬ ‖swapSource 1 + x 10 - swapTarget 1‖ ≤ 1 := incompatible _ h0
    refine ⟨x 10, ?_⟩
    simp [matched, hRange, h0, h1]

end
end MaxCover.MatchingSpec
