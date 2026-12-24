import Lumii.Localize.NearUpper
import Lumii.Localize.Core

/-! Fixed-dimensional cardinality bounds for the unit-ball score menus. -/

namespace Lumii.Localize.Nearest

open Lumii.ScoreBound

private theorem menu_power {D k b : ℕ} (hD : 2 ≤ D) (hk : k ≤ b) :
    1 + k * (b + (D - 1)).choose (D - 1) ≤
      D ^ (D - 1) * (1 + k * b ^ (D - 1)) := by
  have hpow : 1 ≤ D ^ (D - 1) := Nat.one_le_pow _ _ (by omega)
  by_cases hk0 : k = 0
  · simpa [hk0] using hpow
  have hb : 1 ≤ b := by omega
  have hbase : b + (D - 1) ≤ D * b := by
    calc
      b + (D - 1) ≤ b + (D - 1) * b := by
        simpa only [Nat.mul_one] using
          Nat.add_le_add_left (Nat.mul_le_mul_left (D - 1) hb) b
      _ = (1 + (D - 1)) * b := by rw [Nat.add_mul, Nat.one_mul]
      _ = D * b := by
        congr 1
        omega
  have hchoose : (b + (D - 1)).choose (D - 1) ≤ D ^ (D - 1) * b ^ (D - 1) := by
    rw [← Nat.mul_pow]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hbase _)
  calc
    1 + k * (b + (D - 1)).choose (D - 1) ≤
        D ^ (D - 1) + k * (D ^ (D - 1) * b ^ (D - 1)) :=
      Nat.add_le_add hpow (Nat.mul_le_mul_left k hchoose)
    _ = D ^ (D - 1) * (1 + k * b ^ (D - 1)) := by ring

private theorem unit_misses_le {D : ℕ} {I : Type} [Fintype I] (p : I → Point D)
    (s : Point D) (k : ℕ) (hc : Fintype.card I ≤ (captured p s).card + k) :
    (misses p (fun _ => 1) s).card ≤ k := by
  classical
  have hcompl : misses p (fun _ => 1) s = (caught p (fun _ => 1) s)ᶜ := by
    ext i
    simp [misses, caught, not_le]
  rw [hcompl, caught_unit, Finset.card_compl]
  omega

theorem contrast_upper {D : ℕ} (hD : 2 ≤ D) {I : Type} [Fintype I] (p : I → Point D)
    (s : Point D) (k : ℕ) (hk : k ≤ Fintype.card I)
    (hc : Fintype.card I ≤ (captured p s).card + k) (L : ℝ) (hL : 1 ≤ L) :
    ∃ F : Finset (Score I), F.card ≤
        D ^ (D - 1) * (1 + k * (min (Fintype.card I) ⌊L * k⌋₊) ^ (D - 1)) ∧
      (∀ f ∈ F, ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
      Represents (captured p) F (fun w => ∀ i, 1 ≤ w i ∧ w i ≤ L) := by
  have hkfloor : k ≤ ⌊L * k⌋₊ := Nat.le_floor (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg k))
  obtain ⟨F, hcard, hlin, hrep⟩ :=
    bounded_forms p (fun _ => 1) s k (unit_misses_le p s k hc) L hL
  rw [finrank_euclideanSpace_fin] at hcard
  exact ⟨F, hcard.trans (menu_power hD (le_min hk hkfloor)), hlin, hrep⟩

theorem orthant_upper {D : ℕ} (hD : 2 ≤ D) {I : Type} [Fintype I] (p : I → Point D)
    (s : Point D) (k : ℕ) (hk : k ≤ Fintype.card I)
    (hc : Fintype.card I ≤ (captured p s).card + k) :
    ∃ F : Finset (Score I), F.card ≤
        D ^ (D - 1) * (1 + k * (Fintype.card I) ^ (D - 1)) ∧
      (∀ f ∈ F, ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
      Represents (captured p) F (fun w => ∀ i, 0 ≤ w i) := by
  obtain ⟨F, hcard, hlin, hrep⟩ :=
    nonnegative_forms p (fun _ => 1) s k (unit_misses_le p s k hc)
  rw [finrank_euclideanSpace_fin] at hcard
  exact ⟨F, hcard.trans (menu_power hD hk), hlin, hrep⟩

end Lumii.Localize.Nearest
