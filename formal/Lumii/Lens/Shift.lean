import Mathlib

/-! One integer translation preserves all relevant hyperplane incidences. -/

namespace Lumii.Lens

open Finset

def shift (D τ : ℕ) (j : Fin D) : ℤ := (τ : ℤ)^(j.val+1)

/- The constant term is a multiple of the base, but smaller in magnitude. -/
private theorem coeff_eq_zero {n τ K : ℕ} (ht : K < τ) (c : Fin n → ℤ)
    (hc : ∀ j, |c j| ≤ (K : ℤ)) (hz : ∑ j, c j * (τ : ℤ)^j.val = 0) : c = 0 := by
  induction n with
  | zero => exact funext fun j => Fin.elim0 j
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hz
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc,
      ← sum_mul] at hz
    have h0 : c 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (τ : ℤ))
      · rw [eq_neg_of_add_eq_zero_left hz]
        exact dvd_neg.mpr (dvd_mul_left _ _)
      · have := abs_le.mp (hc 0)
        omega
    rw [h0, zero_add] at hz
    have ht' : (τ : ℤ) ≠ 0 := by omega
    have htail := ih (fun j => c j.succ) (fun j => hc j.succ)
      ((mul_eq_zero.mp hz).resolve_right ht')
    funext j
    exact Fin.cases h0 (fun k => congrFun htail k) j

/-- The shift lies off every hyperplane with these bounded integer coefficients. -/
theorem shift_avoids {D τ K : ℕ} (ht : K < τ) (b : Fin D → ℤ) (γ : ℤ)
    (hb : b ≠ 0) (hg : |γ| ≤ (K : ℤ)) (hbk : ∀ j, |b j| ≤ (K : ℤ)) :
    (∑ j, b j * shift D τ j) - γ ≠ 0 := by
  intro hz
  let c : Fin (D+1) → ℤ := Fin.cons (-γ) b
  have hc : ∀ j, |c j| ≤ (K : ℤ) := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [c] using hg
    · simpa [c] using hbk k
  have he : ∑ j, c j * (τ : ℤ)^j.val = 0 := by
    simpa [c, Fin.sum_univ_succ, shift, sub_eq_add_neg, add_comm] using hz
  have hzero := coeff_eq_zero ht c hc he
  apply hb
  funext j
  simpa [c] using congrFun hzero j.succ

/-- Normalize an integer hyperplane equation by its nonzero integral residual. -/
theorem witness_of_coeff {D τ K : ℕ} (ht : K < τ) {ι : Type}
    (p : ι → Fin D → ℤ) (J : Finset ι)
    (h : ∃ (b : Fin D → ℤ) (γ : ℤ), b ≠ 0 ∧ |γ| ≤ (K : ℤ) ∧
      (∀ j, |b j| ≤ (K : ℤ)) ∧ ∀ i ∈ J, ∑ j, b j * p i j = γ) :
    ∃ x : Fin D → ℝ, (∀ j, |x j| ≤ (K : ℝ)) ∧
      (∀ i ∈ J, ∑ j, (((shift D τ j) : ℝ) - p i j) * x j = 1) := by
  obtain ⟨b, γ, hb, hg, hbk, hJ⟩ := h
  let d := (∑ j, b j * shift D τ j) - γ
  have hd : d ≠ 0 := shift_avoids ht b γ hb hg hbk
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  refine ⟨fun j => (b j : ℝ) / d, ?_, ?_⟩
  · intro j
    rw [abs_div]
    have hden : 1 ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
    refine (div_le_self (abs_nonneg _) hden).trans ?_
    exact_mod_cast hbk j
  · intro i hi
    have hrow : ∑ j, (b j : ℝ) * (p i j : ℝ) = γ := by exact_mod_cast hJ i hi
    simp only [← mul_div_assoc, ← sum_div]
    apply (div_eq_one_iff_eq hd').mpr
    simp only [mul_comm _ (b _ : ℝ), mul_sub, sum_sub_distrib, hrow, d,
      Int.cast_sub, Int.cast_sum, Int.cast_mul]

/-- Two points lie on a hyperplane, even when their first two coordinates agree. -/
theorem pair_hyperplane {D : ℕ} (hD : 2 ≤ D) {ι : Type} [DecidableEq ι]
    (p : ι → Fin D → ℤ) (i j : ι) :
    ∃ (b : Fin D → ℝ) (γ : ℝ), b ≠ 0 ∧
      ∀ k ∈ ({i,j} : Finset ι), ∑ t, b t * (p k t : ℝ) = γ := by
  let u : Fin D := ⟨0, by omega⟩
  let v : Fin D := ⟨1, hD⟩
  have huv : u ≠ v := by simp [u, v]
  let dx := (p i u : ℝ) - p j u
  let dy := (p i v : ℝ) - p j v
  by_cases h : dx = 0 ∧ dy = 0
  · refine ⟨Pi.single u 1, p i u, ?_, ?_⟩
    · intro hz
      simpa using congrFun hz u
    · intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · simp [Pi.single_apply, ite_mul]
      · simpa [Pi.single_apply, ite_mul] using (sub_eq_zero.mp h.1).symm
  let b : Fin D → ℝ := Pi.single u dy - Pi.single v dx
  have hdot (k : ι) : ∑ t, b t * (p k t : ℝ) = dy * p k u - dx * p k v := by
    simp [b, sub_mul, sum_sub_distrib, Pi.single_apply, ite_mul]
  refine ⟨b, dy * p i u - dx * p i v, ?_, ?_⟩
  · intro hz
    apply h
    constructor
    · simpa [b, huv, huv.symm] using congrFun hz v
    · simpa [b, huv, huv.symm] using congrFun hz u
  · intro k hk
    rw [hdot]
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · rfl
    · unfold dx dy
      ring

end Lumii.Lens
