import Lumii.PlaneCut.Reduce.Bias

/-! The binomial sum evaluates the sign recurrence without branching over all outcomes. -/

namespace Lumii.PlaneCut.Reduce
noncomputable section

theorem pascal_eq (l m : ℕ) (d : ℝ) : pascal l m d = bad l m d := by
  induction m generalizing d with
  | zero => simp [pascal, bad]
  | succ m ih =>
    let F : ℕ → ℝ := fun i => fail l (d + 2 * (i : ℝ) - (m + 1 : ℕ))
    have hs : (∑ i ∈ Finset.range (m+2), ((m+1).choose i : ℝ) * F i) =
        (∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * F (i+1)) +
        (∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * F i) := by
      rw [Finset.sum_range_succ']
      have hr : ∀ i, (((m+1).choose (i+1) : ℕ) : ℝ) =
          (m.choose i : ℝ) + (m.choose (i+1) : ℝ) := by
        intro i
        rw [Nat.choose_succ_succ, Nat.cast_add]
      simp_rw [hr, add_mul, Finset.sum_add_distrib]
      have ht : (∑ i ∈ Finset.range (m+1), (m.choose (i+1) : ℝ) * F (i+1)) + F 0 =
          ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * F i := by
        conv_rhs => rw [Finset.sum_range_succ']
        rw [Finset.sum_range_succ]
        simp
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
      linarith
    have hp : pascal l (m+1) d = (pascal l m (d+1) + pascal l m (d-1)) / 2 := by
      unfold pascal
      change (∑ i ∈ Finset.range (m+2), ((m+1).choose i : ℝ) * F i) / 2^(m+1) = _
      rw [hs]
      have hplus : (∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * F (i+1)) =
          ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * fail l (d+1+2*(i:ℝ)-m) := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [F]
        congr 2; push_cast; ring
      have hminus : (∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * F i) =
          ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * fail l (d-1+2*(i:ℝ)-m) := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [F]
        congr 2; push_cast; ring
      rw [hplus, hminus, pow_succ]
      ring
    rw [hp, ih, ih, bad]
end
end Lumii.PlaneCut.Reduce
