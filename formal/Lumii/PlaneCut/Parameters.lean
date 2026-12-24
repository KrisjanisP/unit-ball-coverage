import Mathlib

/-! A fixed dyadic ratio suffices for any polynomial bound on compressed masks. -/

namespace Lumii.PlaneCut.Sample

noncomputable section
open scoped Classical
open Filter

private theorem exponential_dominates (C : ℝ) (hC : 0 < C) :
    ∃ v : ℕ, 1 ≤ v ∧ C * (v : ℝ)^2 ≤ (2 : ℝ)^v := by
  have hs : Summable (fun n : ℕ => (n : ℝ)^2 * (1 / 2 : ℝ)^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
  have he : ∀ᶠ n : ℕ in atTop, (n : ℝ)^2 * (1 / 2 : ℝ)^n < 1 / C :=
    hs.tendsto_atTop_zero.eventually (eventually_lt_nhds (by positivity))
  obtain ⟨v, hv, hv1⟩ := (he.and (eventually_ge_atTop 1)).exists
  refine ⟨v, hv1, ?_⟩
  have hp : (0 : ℝ) < 2 ^ v := by positivity
  have hv' : (v : ℝ)^2 / (2 : ℝ)^v < 1 / C := by
    simpa [div_eq_mul_inv] using hv
  have hx : (v : ℝ)^2 < (2 : ℝ)^v / C := by
    convert (div_lt_iff₀ hp).mp hv' using 1; ring
  exact le_of_lt ((lt_div_iff₀ hC).mp hx |> fun h => by nlinarith)

theorem cutting_parameters (A h : ℕ) :
    ∃ v j : ℕ, let ρ := 2 ^ v; let t := 4 * ρ * j
      2 ≤ ρ ∧ 0 < j ∧ 4 * (A * ρ ^ h) < 2 ^ j ∧
        32 * (1 + (t : ℝ) + (t : ℝ)^2 / (4 * (ρ : ℝ))) ≤ (ρ : ℝ)^2 / 2 := by
  let c := Nat.log 2 (4 * A) + 1
  let D := c + h
  have hc : 0 < c := by dsimp [c]; omega
  have hD : 0 < D := by dsimp [D]; omega
  obtain ⟨v, hv, hvbound⟩ :=
    exponential_dominates (1024 * (D : ℝ)^2) (by positivity)
  let j := c + v * h
  let ρ := 2 ^ v
  have hρ : 2 ≤ ρ := by
    dsimp [ρ]
    calc
      2 = 2 ^ (1 : ℕ) := by norm_num
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv
  have hj : 0 < j := by dsimp [j]; omega
  have hjle : j ≤ D * v := by
    dsimp [j, D]
    nlinarith
  have hcard : 4 * (A * ρ ^ h) < 2 ^ j := by
    have hc' : 4 * A < 2 ^ c := by
      exact Nat.lt_pow_succ_log_self (by decide) (4 * A)
    have hp := Nat.mul_lt_mul_of_pos_right hc'
      (show 0 < 2 ^ (v * h) from Nat.pow_pos (by decide : 0 < 2))
    calc
      4 * (A * ρ ^ h) = (4 * A) * 2 ^ (v * h) := by
        simp only [ρ, ← pow_mul]
        ring
      _ < 2 ^ c * 2 ^ (v * h) := hp
      _ = 2 ^ j := by simp only [j, pow_add]
  have hρr : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjler : (j : ℝ) ≤ (D : ℝ) * v := by exact_mod_cast hjle
  have hvnon : (0 : ℝ) ≤ v := by positivity
  have hDnon : (0 : ℝ) ≤ D := by positivity
  have hjnon : (0 : ℝ) ≤ j := by positivity
  have hsquare : (j : ℝ)^2 ≤ (D : ℝ)^2 * (v : ℝ)^2 := by
    nlinarith [sq_nonneg ((D : ℝ) * v - j)]
  have hlarge : 1024 * (j : ℝ)^2 ≤ ρ := by
    have := mul_le_mul_of_nonneg_left hsquare (show (0 : ℝ) ≤ 1024 by norm_num)
    have hvbound' : 1024 * (D : ℝ)^2 * (v : ℝ)^2 ≤ (ρ : ℝ) := by
      simpa [ρ] using hvbound
    nlinarith
  refine ⟨v, j, hρ, hj, hcard, ?_⟩
  have hρpos : (0 : ℝ) < ρ := by linarith
  have hρj : (0 : ℝ) ≤ (ρ : ℝ) * ((j : ℝ)^2 - j) :=
    mul_nonneg (le_of_lt hρpos) (by nlinarith)
  have hρ1 : (0 : ℝ) ≤ (ρ : ℝ) * ((j : ℝ)^2 - 1) :=
    mul_nonneg (le_of_lt hρpos) (by nlinarith)
  have hρlarge : (0 : ℝ) ≤ (ρ : ℝ) * ((ρ : ℝ) - 1024 * (j : ℝ)^2) :=
    mul_nonneg (le_of_lt hρpos) (by linarith)
  have hmain : 32 * (1 + 4 * (ρ : ℝ) * j + 4 * (ρ : ℝ) * (j : ℝ)^2) ≤
      (ρ : ℝ)^2 / 2 := by nlinarith
  have ht : ((4 * ρ * j : ℕ) : ℝ)^2 / (4 * (ρ : ℝ)) =
      4 * (ρ : ℝ) * (j : ℝ)^2 := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  change 32 * (1 + ((4 * ρ * j : ℕ) : ℝ) +
    ((4 * ρ * j : ℕ) : ℝ)^2 / (4 * (ρ : ℝ))) ≤ (ρ : ℝ)^2 / 2
  rw [ht]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hmain

end
end Lumii.PlaneCut.Sample
