import Lumii.ScoreBound.Model

/-! On rational increments, the parallelogram identity controls the slope
of each score. A finite maximum cannot switch to a strictly lower score
for every sufficiently small increment. -/

namespace Lumii.ScoreBound

theorem perturb {I : Type} (F : Finset (Score I)) (hf : ∀ f ∈ F, Preserves f)
    (u v : I → ℝ) (s t : ℝ)
    (h : ∀ n : ℕ, 0 < n → ∃ f ∈ F, s + t / n ≤ f (u + (n : ℝ)⁻¹ • v)) :
    ∃ f ∈ F, s < f u ∨ (s = f u ∧ s + t ≤ f (u + v)) := by
  by_contra hnot
  have hmul : ∀ f ∈ F, ∀ n : ℕ, 0 < n →
      (n : ℝ) * f (u + (n : ℝ)⁻¹ • v) = (n : ℝ) * f u + f (u + v) - f u := by
    intro f hfF n hn
    let g : (I → ℝ) →+ ℝ :=
      { toFun := fun w => f w - f 0
        map_zero' := sub_self _
        map_add' := fun x y => by linarith [hf f hfF x y (x + y) 0 (add_zero _).symm] }
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hsmul : n • (u + (n : ℝ)⁻¹ • v) = n • u + v := by
      funext i
      simp [nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
    have he := congrArg g hsmul
    rw [map_nsmul, map_add g (n • u) v, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at he
    have hv : g (u + v) = g u + g v := map_add g u v
    change (n : ℝ) * (f (u + (n : ℝ)⁻¹ • v) - f 0) =
      (n : ℝ) * (f u - f 0) + (f v - f 0) at he
    change f (u + v) - f 0 = (f u - f 0) + (f v - f 0) at hv
    rw [mul_sub, mul_sub] at he
    linarith
  have hev : ∀ f : Score I, ∃ N : ℕ, f ∈ F → ∀ n : ℕ, N ≤ n → 0 < n →
      (n : ℝ) * f (u + (n : ℝ)⁻¹ • v) < (n : ℝ) * s + t := by
    intro f
    classical
    by_cases hfF : f ∈ F
    · have hnotf : ¬ (s < f u ∨ (s = f u ∧ s + t ≤ f (u + v))) := fun hmem =>
        hnot ⟨f, hfF, hmem⟩
      rcases lt_trichotomy (f u) s with hlt | heq | hgt
      · obtain ⟨N, hN⟩ := exists_nat_gt ((f (u + v) - f u - t) / (s - f u))
        refine ⟨N, fun _ n hNn hn => ?_⟩
        have hlin : f (u + v) - f u - t < (n : ℝ) * s - (n : ℝ) * f u := by
          rw [← mul_sub]
          exact (div_lt_iff₀ (sub_pos.mpr hlt)).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr hNn))
        rw [hmul f hfF n hn]
        linarith
      · have hlt_uv : f (u + v) < s + t :=
          not_le.mp fun hge => hnotf (Or.inr ⟨heq.symm, hge⟩)
        refine ⟨0, fun _ n _ hn => ?_⟩
        rw [hmul f hfF n hn, heq]
        linarith
      · exact (hnotf (Or.inl hgt)).elim
    · exact ⟨0, fun hmem => (hfF hmem).elim⟩
  choose N hN using hev
  let M := F.sup N
  let n := max M 1
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right M 1)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  obtain ⟨f, hfF, hf_ge⟩ := h n hn_pos
  have hle_M : N f ≤ M := Finset.le_sup hfF
  have hlt := hN f hfF n (hle_M.trans (le_max_left M 1)) hn_pos
  have hle_mul : (n : ℝ) * (s + t / n) ≤ (n : ℝ) * f (u + (n : ℝ)⁻¹ • v) :=
    mul_le_mul_of_nonneg_left hf_ge (Nat.cast_nonneg n)
  rw [mul_add, div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hn0, mul_one] at hle_mul
  linarith

end Lumii.ScoreBound
