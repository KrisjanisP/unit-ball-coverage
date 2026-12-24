import Lumii.Localize.QuotaPlace
import Lumii.Reduction.Schedule

/-!
Structural charge and compiled weight-script cost bounds for quota profiles.
These bounds do not account for geometry, ROM, or RAM.
-/

open Lumii.Reduction Lumii.WeightScript

namespace Lumii.Localize.Profile

open private loop_charge from Lumii.Reduction.Schedule

variable {ι : Type} [Fintype ι]

theorem sphereProfile_charge (L : List ι) (hL : L.length ≤ Fintype.card ι) (d : ℕ)
    (a : ι → Vec (d+3)) (b : ι → ℝ) (c : Vec (d+3)) :
    (sphereProfile L d a b c).charge ≤ (4+3*d) * (Fintype.card ι+1)^(d+2) := by
  induction d generalizing b with
  | zero =>
    rw [sphereProfile, capProfile, Search.charge_map, framedProfile]
    apply loop_charge 1 0
    · exact le_rfl
    · simpa only [List.length_cons, List.length_map] using Nat.succ_le_succ hL
    · intro i
      simp [Search.charge]
  | succ d ih =>
    rw [sphereProfile]
    apply loop_charge (4+3*d) (d+1)
    · rw [peakProbe, Search.charge]
      exact Nat.le_self_pow (by decide) _
    · exact hL.trans (Nat.le_succ _)
    · intro i
      split
      · rw [Search.charge_map]
        exact ih _ _ _
      · rw [peakProbe, Search.charge]
        exact (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem placeProfile_charge (L : List ι) (hL : L.length ≤ Fintype.card ι) (d : ℕ)
    (p : ι → Vec (d+2)) (r : ι → ℝ) (s : ι → Bool) (z : Vec (d+2)) :
    (placeProfile L d p r s z).charge ≤ (4+3*d) * (Fintype.card ι+1)^(d+2) := by
  cases d with
  | zero =>
    rw [placeProfile, planeProfile]
    apply loop_charge 1 0
    · exact le_rfl
    · simpa only [List.length_cons, List.length_map] using Nat.succ_le_succ hL
    · intro i
      simp [Search.charge]
  | succ d =>
    rw [placeProfile]
    apply loop_charge (4+3*d) (d+1)
    · rw [Search.charge]
      exact Nat.le_self_pow (by decide) _
    · exact hL.trans (Nat.le_succ _)
    · intro i
      rw [Search.charge_map]
      exact sphereProfile_charge L hL d _ _ _

theorem profile_cost (L : List ι) (hL : L.length ≤ Fintype.card ι) (d : ℕ)
    (p : ι → Vec (d+2)) (r : ι → ℝ) (s : ι → Bool) (z : Vec (d+2)) :
    ((placeProfile L d p r s z).compile.cost : ℝ) ≤
      (planFactor+8) * ((4+3*d : ℕ) : ℝ) * ((Fintype.card ι : ℝ)+1)^(d+2) := by
  refine (placeProfile L d p r s z).compile_cost.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith [planFactor_nonneg])
  exact_mod_cast placeProfile_charge L hL d p r s z

theorem uniform_cost (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] (L : List ι),
      L.length ≤ Fintype.card ι →
      ∀ (p : ι → Vec (d+2)) (r : ι → ℝ) (s : ι → Bool) (z : Vec (d+2)),
        (placeProfile L d p r s z).compile.cost ≤ C * (Fintype.card ι+1)^(d+2) := by
  obtain ⟨C, hC⟩ := exists_nat_gt ((planFactor+8) * ((4+3*d : ℕ) : ℝ))
  have hnonneg : 0 ≤ (planFactor+8) * ((4+3*d : ℕ) : ℝ) :=
    mul_nonneg (by linarith [planFactor_nonneg]) (Nat.cast_nonneg _)
  have hpos : 0 < C := by exact_mod_cast hnonneg.trans_lt hC
  refine ⟨C, hpos, ?_⟩
  intro ι _ L hL p r s z
  have h := (profile_cost L hL d p r s z).trans
    (mul_le_mul_of_nonneg_right hC.le (by positivity : 0 ≤ ((Fintype.card ι : ℝ)+1)^(d+2)))
  exact_mod_cast h

end Lumii.Localize.Profile
