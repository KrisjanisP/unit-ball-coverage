import Lumii.Reduction.Frontier

/-!
Any three tetrahedral translation votes fit in a closed ball of radius
`5/3`. No such ball covers all four.
-/

open scoped Classical

namespace MaxCover.Consensus

noncomputable section

def vote : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![1, 1, 1],
    WithLp.toLp 2 ![1, -1, -1],
    WithLp.toLp 2 ![-1, 1, -1],
    WithLp.toLp 2 ![-1, -1, 1]]

private lemma dist_sq_coords (x y : EuclideanSpace ℝ (Fin 3)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply]

theorem triple (i : Fin 4) :
    ∀ j : Fin 4, j ≠ i → dist ((-(1 / 3 : ℝ)) • vote i) (vote j) ≤ 5 / 3 := by
  intro j hij
  rw [← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 3), dist_sq_coords]
  simp only [PiLp.smul_apply, smul_eq_mul]
  fin_cases i, j <;> first | exact absurd rfl hij | norm_num [vote]

theorem no_four (t : EuclideanSpace ℝ (Fin 3)) : ¬ ∀ i, dist t (vote i) ≤ 5 / 3 := by
  intro h
  have hsq : ∀ i : Fin 4, dist t (vote i) ^ 2 ≤ (5 / 3 : ℝ) ^ 2 := fun i =>
    (sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 3)).mpr (h i)
  have hle : ∑ i : Fin 4, dist t (vote i) ^ 2 ≤ 100 / 9 := by
    calc
      ∑ i : Fin 4, dist t (vote i) ^ 2
          ≤ ∑ _i : Fin 4, (5 / 3 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hsq i
      _ = 100 / 9 := by rw [Fin.sum_univ_four]; norm_num
  have hsum : ∑ i : Fin 4, dist t (vote i) ^ 2 = 4 * ‖t‖ ^ 2 + 12 := by
    rw [Fin.sum_univ_four]
    simp only [dist_sq_coords]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [vote, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hsum] at hle
  nlinarith [sq_nonneg ‖t‖]

theorem optimum :
    (∃ t, (Finset.univ.filter (fun i => dist t (vote i) ≤ 5 / 3)).card = 3) ∧
    ∀ t, (Finset.univ.filter (fun i => dist t (vote i) ≤ 5 / 3)).card ≤ 3 := by
  constructor
  · refine ⟨(-(1 / 3 : ℝ)) • vote 0, ?_⟩
    have h0 : ¬ dist ((-(1 / 3 : ℝ)) • vote 0) (vote 0) ≤ 5 / 3 := by
      intro h
      apply no_four ((-(1 / 3 : ℝ)) • vote 0)
      intro j
      rcases eq_or_ne j 0 with rfl | hj
      · exact h
      · exact triple 0 j hj
    have heq : Finset.univ.filter (fun i => dist ((-(1 / 3 : ℝ)) • vote 0) (vote i) ≤ 5 / 3) =
        Finset.univ.erase (0 : Fin 4) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun hj h0' => h0 (h0' ▸ hj), triple 0 j⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 4)),
      Finset.card_univ, Fintype.card_fin]
  · intro t
    obtain ⟨i, hi⟩ := not_forall.mp (no_four t)
    have hnot : i ∉ Finset.univ.filter (fun j => dist t (vote j) ≤ 5 / 3) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi
    have hlt : (Finset.univ.filter (fun j => dist t (vote j) ≤ 5 / 3)).card < Fintype.card (Fin 4) :=
      Finset.card_lt_univ_of_notMem hnot
    rw [Fintype.card_fin] at hlt
    exact Nat.le_of_lt_succ hlt

end
end MaxCover.Consensus
