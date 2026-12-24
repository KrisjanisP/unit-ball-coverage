import Mathlib

/-! Sum the local work on each level (all cells, including carried ones)
and the live storage along a path. Costs are hypotheses, not estimates of
the evaluation cost of noncomputable Lean definitions. -/

namespace Lumii.PlaneCut.Cost

open Finset

theorem cell_bound (ρ A : ℝ) (C : ℕ → ℝ)
    (hρ : 2 ≤ ρ) (hA : 0 ≤ A) (h0 : C 0 ≤ 1)
    (hstep : ∀ j, C (j + 1) ≤ A * (ρ ^ (j + 1)) ^ 2 + ρ ^ 2 / 2 * C j) :
    ∀ j, C j ≤ (2 * A + 1) * (ρ ^ j) ^ 2 := by
  intro j
  induction j with
  | zero => simpa using (show C 0 ≤ 2 * A + 1 by linarith)
  | succ j ih =>
    have hp : 0 ≤ ρ ^ 2 / 2 := by positivity
    calc
      C (j + 1) ≤ A * (ρ ^ (j + 1)) ^ 2 + ρ ^ 2 / 2 * C j := hstep j
      _ ≤ A * (ρ ^ (j + 1)) ^ 2 + ρ ^ 2 / 2 * ((2 * A + 1) * (ρ ^ j) ^ 2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left ih hp) _
      _ ≤ (2 * A + 1) * (ρ ^ (j + 1)) ^ 2 := by
        rw [pow_succ ρ j]
        nlinarith [sq_nonneg (ρ ^ j), sq_nonneg ρ,
          mul_nonneg hA (sq_nonneg (ρ ^ j * ρ))]

/-- The summable coefficient after reversing the levels, independent of input size. -/
noncomputable def workSeries (ρ : ℝ) (β : ℕ) : ℝ :=
  ∑' i : ℕ, ((i + 1 : ℕ) : ℝ) ^ β * (ρ⁻¹) ^ (i + 1)

theorem shifted_summable (ρ : ℝ) (β : ℕ) (hρ : 2 ≤ ρ) :
    Summable (fun i : ℕ => ((i + 1 : ℕ) : ℝ) ^ β * (ρ⁻¹) ^ (i + 1)) := by
  have hr : ‖ρ⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have h := summable_pow_mul_geometric_of_norm_lt_one β hr
  exact (summable_nat_add_iff 1).2 h

theorem work_bound (ρ m A B : ℝ) (J β : ℕ) (C W : ℕ → ℝ)
    (hρ : 2 ≤ ρ) (hm : 1 ≤ m) (hJ : ρ ^ J ≤ m)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : C 0 ≤ 1)
    (hstep : ∀ j, C (j + 1) ≤ A * (ρ ^ (j + 1)) ^ 2 + ρ ^ 2 / 2 * C j)
    (hW : ∀ j ≤ J, W j ≤ C j * B * (m / ρ ^ j) *
      (((J - j : ℕ) : ℝ) + 1) ^ β) :
    ∑ j ∈ range (J + 1), W j ≤
      ((2 * A + 1) * B * ρ * workSeries ρ β) * m ^ 2 := by
  have hr : 0 < ρ := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hK : 0 ≤ (2 * A + 1) * B := by positivity
  have hc := cell_bound ρ A C hρ hA h0 hstep
  have hsum : ∑ i ∈ range (J + 1),
      (((i + 1 : ℕ) : ℝ) ^ β * (ρ⁻¹) ^ (i + 1)) ≤ workSeries ρ β := by
    apply (shifted_summable ρ β hρ).sum_le_tsum
    intro i hi
    positivity
  have hpoint : ∀ j ≤ J, W j ≤
      ((2 * A + 1) * B * ρ * m ^ 2) *
        (((J - j + 1 : ℕ) : ℝ) ^ β * (ρ⁻¹) ^ (J - j + 1)) := by
    intro j hj
    have hp : 0 < ρ ^ j := pow_pos hr _
    have hpJ : ρ ^ J = ρ ^ j * ρ ^ (J - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    have hn : 0 ≤ (((J - j : ℕ) : ℝ) + 1) ^ β := by positivity
    have hbound : C j * B * (m / ρ ^ j) *
        (((J - j : ℕ) : ℝ) + 1) ^ β ≤
        (2 * A + 1) * B * m * ρ ^ j *
        (((J - j : ℕ) : ℝ) + 1) ^ β := by
      have hh := mul_le_mul_of_nonneg_right (hc j) hB
      have hh := mul_le_mul_of_nonneg_right hh (div_nonneg hm0 hp.le)
      have hh := mul_le_mul_of_nonneg_right hh hn
      convert hh using 1
      field_simp
    have hratio : ρ ^ j ≤ m * (ρ⁻¹) ^ (J - j) := by
      rw [inv_pow]
      apply (le_div_iff₀ (pow_pos hr _)).2
      nlinarith [hJ]
    have hmul := mul_le_mul_of_nonneg_left hratio (mul_nonneg hK hm0)
    have hmul := mul_le_mul_of_nonneg_right hmul hn
    have heq : ρ * (ρ⁻¹) ^ (J - j + 1) = (ρ⁻¹) ^ (J - j) := by
      rw [pow_succ]
      field_simp
    have hlast : (2 * A + 1) * B * m * ρ ^ j *
        (((J - j : ℕ) : ℝ) + 1) ^ β ≤
        ((2 * A + 1) * B * ρ * m ^ 2) *
        (((J - j + 1 : ℕ) : ℝ) ^ β * (ρ⁻¹) ^ (J - j + 1)) := by
      push_cast
      calc
        _ ≤ (2 * A + 1) * B * m * (m * (ρ⁻¹) ^ (J - j)) *
            (((J - j : ℕ) : ℝ) + 1) ^ β := hmul
        _ = _ := by rw [← heq]; ring
    exact (hW j hj).trans (hbound.trans hlast)
  calc
    ∑ j ∈ range (J + 1), W j ≤
        ∑ j ∈ range (J + 1), ((2 * A + 1) * B * ρ * m ^ 2) *
          (((J - j + 1 : ℕ) : ℝ) ^ β * (ρ⁻¹) ^ (J - j + 1)) := by
      apply sum_le_sum
      intro j hj
      exact hpoint j (by simpa using hj)
    _ = ((2 * A + 1) * B * ρ * m ^ 2) *
        ∑ i ∈ range (J + 1), (((i + 1 : ℕ) : ℝ) ^ β * (ρ⁻¹) ^ (i + 1)) := by
      rw [← Finset.mul_sum]
      congr 1
      simpa using (Finset.sum_range_reflect
        (fun i : ℕ => (((i + 1 : ℕ) : ℝ) ^ β * (ρ⁻¹) ^ (i + 1))) (J + 1))
    _ ≤ ((2 * A + 1) * B * ρ * m ^ 2) * workSeries ρ β :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((2 * A + 1) * B * ρ * workSeries ρ β) * m ^ 2 := by ring

theorem memory_bound (ρ m B : ℝ) (J : ℕ) (w : ℕ → ℝ)
    (hρ : 2 ≤ ρ) (hm : 1 ≤ m) (hJ : ρ ^ J ≤ m) (hB : 0 ≤ B)
    (hw : ∀ j ≤ J, w j ≤ B * (1 + m / ρ ^ j)) :
    ∑ j ∈ range (J + 1), w j ≤
      (2 * B * (∑' i : ℕ, (ρ⁻¹) ^ i)) * m := by
  have hr : 0 < ρ := by linarith
  have hq : 0 ≤ ρ⁻¹ := by positivity
  have hq1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hs : Summable (fun i : ℕ => (ρ⁻¹) ^ i) :=
    summable_geometric_of_lt_one hq hq1
  have hsum : ∑ i ∈ range (J + 1), (ρ⁻¹) ^ i ≤ ∑' i : ℕ, (ρ⁻¹) ^ i :=
    hs.sum_le_tsum (range (J + 1)) (by intro i hi; positivity)
  have hpoint : ∀ j ≤ J, w j ≤ (2 * B * m) * (ρ⁻¹) ^ j := by
    intro j hj
    have hp : 0 < ρ ^ j := pow_pos hr _
    have hpJ : ρ ^ j ≤ ρ ^ J := pow_le_pow_right₀ (by linarith) hj
    have hd : 1 ≤ m / ρ ^ j := (le_div_iff₀ hp).2 (by linarith)
    calc
      w j ≤ B * (1 + m / ρ ^ j) := hw j hj
      _ ≤ B * (2 * (m / ρ ^ j)) :=
        mul_le_mul_of_nonneg_left (by linarith) hB
      _ = (2 * B * m) * (ρ⁻¹) ^ j := by rw [inv_pow]; ring
  calc
    ∑ j ∈ range (J + 1), w j ≤
        ∑ j ∈ range (J + 1), (2 * B * m) * (ρ⁻¹) ^ j := by
      apply sum_le_sum
      intro j hj
      exact hpoint j (by simpa using hj)
    _ = (2 * B * m) * ∑ i ∈ range (J + 1), (ρ⁻¹) ^ i := by rw [mul_sum]
    _ ≤ (2 * B * m) * ∑' i : ℕ, (ρ⁻¹) ^ i :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 * B * (∑' i : ℕ, (ρ⁻¹) ^ i)) * m := by ring

theorem log_charge_bound (ρ m : ℝ) (J j β : ℕ) (k : ℕ)
    (hρ : 2 ≤ ρ) (hJ : ρ ^ J ≤ m) (hJupper : m < ρ ^ (J + 1))
    (hj : j ≤ J) (hk : (k : ℝ) ≤ m / ρ ^ j) :
    ((k : ℝ) + 1) * (1 + Real.log ((k : ℝ) + 1)) ^ β ≤
      (2 * (1 + 2 * Real.log ρ) ^ β) * (m / ρ ^ j) *
        (((J - j : ℕ) : ℝ) + 1) ^ β := by
  have hr : 0 < ρ := by linarith
  have hp : 0 < ρ ^ j := pow_pos hr _
  have hpow : ρ ^ j ≤ ρ ^ J := pow_le_pow_right₀ (by linarith) hj
  have hd : 1 ≤ m / ρ ^ j := (le_div_iff₀ hp).2 (by linarith)
  have hdiv : m / ρ ^ j ≤ ρ ^ (J - j + 1) := by
    apply (div_le_iff₀ hp).2
    have he : J - j + 1 + j = J + 1 := by omega
    rw [← pow_add, he]
    exact hJupper.le
  have hkp : (k : ℝ) + 1 ≤ 2 * (m / ρ ^ j) := by linarith
  have hlarge : (k : ℝ) + 1 ≤ ρ ^ (J - j + 2) := by
    calc
      _ ≤ 2 * (m / ρ ^ j) := hkp
      _ ≤ 2 * ρ ^ (J - j + 1) := by gcongr
      _ ≤ ρ * ρ ^ (J - j + 1) := by gcongr
      _ = ρ ^ (J - j + 2) := by rw [pow_succ]; ring
  have hlogρ : 0 ≤ Real.log ρ := Real.log_nonneg (by linarith)
  have hlog : Real.log ((k : ℝ) + 1) ≤
      (((J - j : ℕ) : ℝ) + 2) * Real.log ρ := by
    have h := Real.log_le_log (show 0 < (k : ℝ) + 1 by positivity) hlarge
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hlog0 : 0 ≤ 1 + Real.log ((k : ℝ) + 1) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (k : ℝ) + 1 by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      linarith)
    linarith
  have hb : 1 + Real.log ((k : ℝ) + 1) ≤
      (1 + 2 * Real.log ρ) * (((J - j : ℕ) : ℝ) + 1) := by
    have hx : 0 ≤ ((J - j : ℕ) : ℝ) := by positivity
    nlinarith [mul_nonneg hlogρ hx]
  have hpowlog := pow_le_pow_left₀ hlog0 hb β
  have hnon : 0 ≤ 2 * (m / ρ ^ j) := by positivity
  calc
    _ ≤ (2 * (m / ρ ^ j)) *
        ((1 + 2 * Real.log ρ) * (((J - j : ℕ) : ℝ) + 1)) ^ β :=
      mul_le_mul hkp hpowlog (pow_nonneg hlog0 _) hnon
    _ = _ := by rw [mul_pow]; ring

theorem terminal_size (ρ m : ℝ) (J : ℕ) (k : ℕ)
    (hρ : 2 ≤ ρ) (hJupper : m < ρ ^ (J + 1))
    (hk : (k : ℝ) ≤ m / ρ ^ J) : (k : ℝ) < ρ := by
  have hp : 0 < ρ ^ J := pow_pos (by linarith) _
  have : m / ρ ^ J < ρ := (div_lt_iff₀ hp).2 (by
    rw [pow_succ] at hJupper
    nlinarith)
  exact lt_of_le_of_lt hk this

theorem log_work_bound {α : Type*} (ρ m A B : ℝ) (J β : ℕ)
    (cells : ℕ → List α) (k : α → ℕ) (cost : α → ℝ)
    (hρ : 2 ≤ ρ) (hm : 1 ≤ m) (hJ : ρ ^ J ≤ m)
    (hJupper : m < ρ ^ (J + 1)) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : ((cells 0).length : ℝ) ≤ 1)
    (hstep : ∀ j, ((cells (j + 1)).length : ℝ) ≤
      A * (ρ ^ (j + 1)) ^ 2 + ρ ^ 2 / 2 * ((cells j).length : ℝ))
    (hk : ∀ j ≤ J, ∀ a ∈ cells j, (k a : ℝ) ≤ m / ρ ^ j)
    (hcost : ∀ j ≤ J, ∀ a ∈ cells j, cost a ≤
      B * ((k a : ℝ) + 1) * (1 + Real.log ((k a : ℝ) + 1)) ^ β) :
    ∑ j ∈ range (J + 1), ((cells j).map cost).sum ≤
      ((2 * A + 1) * (B * (2 * (1 + 2 * Real.log ρ) ^ β)) *
        ρ * workSeries ρ β) * m ^ 2 := by
  have hconst : 0 ≤ B * (2 * (1 + 2 * Real.log ρ) ^ β) := by
    have : 0 ≤ Real.log ρ := Real.log_nonneg (by linarith)
    positivity
  apply work_bound ρ m A (B * (2 * (1 + 2 * Real.log ρ) ^ β)) J β
    (fun j => ((cells j).length : ℝ)) (fun j => ((cells j).map cost).sum)
    hρ hm hJ hA hconst h0 hstep
  intro j hj
  have hone : ∀ a ∈ cells j, cost a ≤
      (B * (2 * (1 + 2 * Real.log ρ) ^ β)) * (m / ρ ^ j) *
        (((J - j : ℕ) : ℝ) + 1) ^ β := by
    intro a ha
    have h := mul_le_mul_of_nonneg_left
      (log_charge_bound ρ m J j β (k a) hρ hJ hJupper hj (hk j hj a ha)) hB
    calc
      cost a ≤ B * ((k a : ℝ) + 1) * (1 + Real.log ((k a : ℝ) + 1)) ^ β :=
        hcost j hj a ha
      _ ≤ _ := by nlinarith
  have hs := List.sum_le_sum (l := cells j) (f := cost)
    (g := fun _ => (B * (2 * (1 + 2 * Real.log ρ) ^ β)) * (m / ρ ^ j) *
      (((J - j : ℕ) : ℝ) + 1) ^ β) hone
  simpa [List.map_const, List.sum_replicate, nsmul_eq_mul, mul_assoc] using hs

end Lumii.PlaneCut.Cost
