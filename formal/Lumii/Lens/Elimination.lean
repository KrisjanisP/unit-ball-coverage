import Lumii.Lens.Equations

/-! Elimination preserves a fixed linear combination representing any
solution and makes every column solve the rows processed so far. -/

open Lumii.Reduction
open scoped InnerProductSpace

namespace Lumii.Lens.Elimination
noncomputable section
open scoped Classical

variable {d n : ℕ}

private lemma pick_spec (M : Columns d) (r : Equation d → ℝ) :
    (pick M r = 0 ∧ ∀ j, r (M.get j) = 0) ∨
      ∃ j, pick M r = M.get j ∧ r (M.get j) ≠ 0 := by
  have aux (l : List (Fin (d+1))) :
      let w := l.foldr (fun j u => if r (M.get j) = 0 then u else M.get j) 0
      (w = 0 ∧ ∀ j ∈ l, r (M.get j) = 0) ∨ ∃ j, w = M.get j ∧ r (M.get j) ≠ 0 := by
    induction l with
    | nil => simp
    | cons j l ih =>
      by_cases hj : r (M.get j) = 0
      · simp only [List.foldr_cons, ite_eq_left hj]
        rcases ih with ⟨hw, ht⟩ | h
        · exact .inl ⟨hw, List.forall_mem_cons.mpr ⟨hj, ht⟩⟩
        · exact .inr h
      · exact .inr ⟨j, ite_eq_right hj, hj⟩
  simpa [pick] using aux (List.finRange (d+1))

private lemma residual_eliminate (M : Columns d) (x y : Vec d) (j : Fin (d+1)) :
    residual y ((eliminate M x).get j) = residual y (M.get j) -
      residual x (M.get j) / residual x (pick M (residual x)) * residual y (pick M (residual x)) := by
  simp only [eliminate, residual, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    inner_sub_left, real_inner_smul_left, smul_eq_mul]
  ring

private lemma eliminate_old (M : Columns d) (x y : Vec d)
    (hy : ∀ j, residual y (M.get j) = 0) (j : Fin (d+1)) :
    residual y ((eliminate M x).get j) = 0 := by
  have hp : residual y (pick M (residual x)) = 0 := by
    rcases pick_spec M (residual x) with ⟨h, _⟩ | ⟨k, h, _⟩
    · simp [h, residual]
    · rw [h, hy]
  rw [residual_eliminate, hp, hy, mul_zero, sub_zero]

private lemma eliminate_new (M : Columns d) (x : Vec d) (j : Fin (d+1)) :
    residual x ((eliminate M x).get j) = 0 := by
  rw [residual_eliminate]
  rcases pick_spec M (residual x) with ⟨_, hz⟩ | ⟨k, hp, hk⟩
  · rw [hz j, zero_div, zero_mul, sub_zero]
  · rw [hp, div_mul_cancel₀ _ hk, sub_self]

private lemma initial_combination (v : Equation d) :
    ∃ c : Fin (d+1) → ℝ, ∑ j, c j • (initial d).get j = v := by
  refine ⟨Fin.cases v.2 (fun j => v.1 j), ?_⟩
  rw [Fin.sum_univ_succ]
  apply Prod.ext
  · simpa [initial, Prod.fst_sum] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v.1
  · simp [initial, Prod.snd_sum]

private lemma eliminate_combination (M : Columns d) (c : Fin (d+1) → ℝ)
    (v : Equation d) (x : Vec d) (hc : ∑ j, c j • M.get j = v) (hx : residual x v = 0) :
    ∑ j, c j • (eliminate M x).get j = v := by
  have hz : ∑ j, c j * residual x (M.get j) = 0 := by
    rw [← hc] at hx
    simpa only [residual, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      sum_inner, real_inner_smul_left, smul_eq_mul, mul_sub, Finset.sum_sub_distrib] using hx
  simp only [eliminate, smul_sub, smul_smul, ← mul_div_assoc, Finset.sum_sub_distrib,
    ← Finset.sum_smul, ← Finset.sum_div, hz, zero_div, zero_smul, sub_zero, hc]

private lemma fold_spec (p : Fin n → Vec d) (keep : Fin n → Bool)
    (v : Equation d) (hv : ∀ i, keep i = true → residual (p i) v = 0)
    (c : Fin (d+1) → ℝ) (hc : ∑ j, c j • (initial d).get j = v) (l : List (Fin n)) :
    let M := l.foldl (update p keep) (initial d)
    (∑ j, c j • M.get j = v) ∧ ∀ i ∈ l, keep i = true → ∀ j, residual (p i) (M.get j) = 0 := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨hc, by simp⟩
  | append_singleton l i ih =>
    obtain ⟨hcomb, hrows⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.mem_append,
      List.mem_singleton, update]
    by_cases hi : keep i = true
    · rw [ite_eq_left hi]
      refine ⟨eliminate_combination _ _ _ _ hcomb (hv i hi), ?_⟩
      rintro k (hk | rfl) hkeep
      · exact eliminate_old _ _ _ (hrows k hk hkeep)
      · exact eliminate_new _ _
    · rw [ite_eq_right hi]
      refine ⟨hcomb, ?_⟩
      rintro k (hk | rfl) hkeep
      · exact hrows k hk hkeep
      · exact (hi hkeep).elim

theorem solve_spec {d n : ℕ} (p : Fin n → Vec d) (keep : Fin n → Bool)
    (h : ∃ v : Equation d, v.1 ≠ 0 ∧ ∀ i, keep i = true → residual (p i) v = 0) :
    (solve p keep).1 ≠ 0 ∧ ∀ i, keep i = true → residual (p i) (solve p keep) = 0 := by
  obtain ⟨v, hne, hv⟩ := h
  obtain ⟨c, hc⟩ := initial_combination v
  obtain ⟨hcomb, hrows⟩ := fold_spec p keep v hv c hc (List.finRange n)
  let M := (List.finRange n).foldl (update p keep) (initial d)
  rcases pick_spec M (fun u => ‖u.1‖) with ⟨_, hz⟩ | ⟨j, hp, hj⟩
  · exfalso
    apply hne
    rw [← hcomb, Prod.fst_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [Prod.smul_fst, norm_eq_zero.mp (hz j), smul_zero]
  · unfold solve
    rw [hp]
    exact ⟨norm_ne_zero_iff.mp hj, fun i hi => hrows i (List.mem_finRange i) hi j⟩

end
end Lumii.Lens.Elimination
