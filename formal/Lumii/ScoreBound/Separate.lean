import Lumii.ScoreBound.Near

/-! Increasing one label benefits the first pattern while the other
demand's optimum stays at most `2D` after a unit increase. -/

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

theorem demand_loss {D m : ℕ} {b c : Choice D m} (h : b ≠ c) :
    prize (pattern c) (demand b) + 1 ≤ 2 * (D : ℝ) := by
  have hagr_nat : agreements b c + 1 ≤ D := by
    have hlt := pair_agreements h c
    rw [agreements_self c] at hlt
    omega
  have hagr : ((agreements b c + 1 : ℕ) : ℝ) ≤ (D : ℝ) :=
    Nat.cast_le.mpr hagr_nat
  push_cast at hagr
  rw [demand_prize]
  linarith

theorem separate {D m : ℕ} (hD : 0 < D) (hm : 0 < m) {b c : Choice D m} (hne : b ≠ c) :
    ∃ v : Label D m → ℝ, (∀ i, 0 ≤ v i) ∧
      (∀ t : ℝ, prize (captured site (centre b)) (demand b + t • v) = 2 * (D : ℝ) + t) ∧
      (∀ x : Point D, prize (captured site x) (demand c + v) ≤ 2 * (D : ℝ)) := by
  have hnsub : ¬ pattern b ⊆ pattern c := by
    intro hsub
    have heq : pattern b = pattern c :=
      Finset.eq_of_subset_of_card_le hsub (by rw [pattern_size b, pattern_size c])
    exact hne (pattern_injective heq)
  obtain ⟨i, hib, hic⟩ : ∃ i ∈ pattern b, i ∉ pattern c := by
    by_contra h
    exact hnsub fun j hj => by
      by_contra hjc
      exact h ⟨j, hj, hjc⟩
  let v : Label D m → ℝ := fun j => if j = i then 1 else 0
  have hv_nonneg : ∀ j, 0 ≤ v j := fun j => by
    by_cases hj : j = i <;> simp [v, hj]
  have prize_add (S : Finset (Label D m)) (w₁ w₂ : Label D m → ℝ) :
      prize S (w₁ + w₂) = prize S w₁ + prize S w₂ := by
    simp only [prize, Pi.add_apply, Finset.sum_add_distrib]
  have prize_smul (S : Finset (Label D m)) (t : ℝ) (w : Label D m → ℝ) :
      prize S (t • w) = t * prize S w := by
    simp only [prize, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hv_mem {S : Finset (Label D m)} (hiS : i ∈ S) : prize S v = 1 := by
    change (∑ j ∈ S, if j = i then (1 : ℝ) else 0) = 1
    exact Finset.sum_ite_eq_of_mem' S i (fun _ => (1 : ℝ)) hiS
  have hv_notMem {S : Finset (Label D m)} (hiS : i ∉ S) : prize S v = 0 := by
    change (∑ j ∈ S, if j = i then (1 : ℝ) else 0) = 0
    exact Finset.sum_eq_zero fun j hj => ite_eq_right (by rintro rfl; exact hiS hj)
  have hv_le (S : Finset (Label D m)) : prize S v ≤ 1 := by
    by_cases hiS : i ∈ S
    · exact (hv_mem hiS).le
    · rw [hv_notMem hiS]
      exact zero_le_one
  refine ⟨v, hv_nonneg, ?_, ?_⟩
  · intro t
    rw [at_centre hD hm b, prize_add, prize_smul, demand_prize, agreements_self, hv_mem hib]
    ring
  · intro x
    have hw : ∀ j, 0 ≤ (demand c + v) j := fun j =>
      add_nonneg (bits_nonneg (bits_demand c) j) (hv_nonneg j)
    obtain ⟨d, hd⟩ := prize_le_pattern hD hm hw x
    refine hd.trans ?_
    rw [prize_add]
    by_cases hcd : c = d
    · rw [← hcd, demand_prize, agreements_self, hv_notMem hic]
      linarith
    · have hloss := demand_loss hcd
      have hvd := hv_le (pattern d)
      linarith

end
end Lumii.ScoreBound
