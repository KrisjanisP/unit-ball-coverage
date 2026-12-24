import Lumii.PlaneCut.Reduce.Compress

/-!
Use the first dyadic ratio passing an integer inequality. The terminating
test contains neither real logarithms nor the exponential tail estimate.
-/

namespace Lumii.PlaneCut.Reduce
noncomputable section

variable {K : Type}

def Catalogue.power (C : Catalogue K) (ρ : ℕ) :=
  Nat.log 2 (4 * (C.envelope * ρ^(4*C.h))) + 1

def accepts (ρ j : ℕ) : Prop :=
  let t := 4 * ρ * j
  64 * ρ * (1+t) + 16 * t^2 ≤ ρ^3

theorem accepts_iff {ρ : ℕ} (hr : 0 < ρ) (j : ℕ) :
    accepts ρ j ↔
      let t := 4 * ρ * j
      32 * (1 + (t : ℝ) + (t : ℝ)^2 / (4 * (ρ : ℝ))) ≤ (ρ : ℝ)^2 / 2 := by
  let t := 4 * ρ * j
  have hr' : (0 : ℝ) < ρ := by positivity
  have eq : accepts ρ j ↔
      64 * (ρ : ℝ) * (1 + (t : ℝ)) + 16 * (t : ℝ)^2 ≤ (ρ : ℝ)^3 := by
    change 64 * ρ * (1+t) + 16 * t^2 ≤ ρ^3 ↔ _
    norm_cast
  rw [eq]
  change _ ↔ 32 * (1 + (t : ℝ) + (t : ℝ)^2 / (4 * (ρ : ℝ))) ≤ (ρ : ℝ)^2 / 2
  field_simp
  constructor <;> intro h <;> linarith

def Catalogue.good (C : Catalogue K) (v : ℕ) : Prop :=
  2 ≤ 2^v ∧ accepts (2^v) (C.power (2^v))

instance (C : Catalogue K) : DecidablePred C.good :=
  fun _ => by unfold Catalogue.good accepts; dsimp only; infer_instance

theorem Catalogue.terminates (C : Catalogue K) : ∃ v, C.good v := by
  obtain ⟨v, j, hr, hj, hb, hc⟩ := Sample.cutting_parameters C.envelope (4*C.h)
  let ρ := 2 ^ v
  have hp : C.power ρ ≤ j := by
    unfold power
    by_cases hz : 4 * (C.envelope * ρ^(4*C.h)) = 0
    · simpa [hz] using (show Nat.log 2 0 + 1 ≤ j from hj)
    exact Nat.log_lt_of_lt_pow hz hb
  have ht := Nat.mul_le_mul_left (4*ρ) hp
  have h := (accepts_iff (ρ := ρ) (by unfold ρ; positivity) j).mpr hc
  refine ⟨v, hr, le_trans ?_ h⟩
  change 64 * ρ * (1 + 4*ρ*C.power ρ) + 16 * (4*ρ*C.power ρ)^2 ≤
    64 * ρ * (1 + 4*ρ*j) + 16 * (4*ρ*j)^2
  gcongr

def Catalogue.tune (C : Catalogue K) : Parameters C :=
  let v := Nat.find C.terminates
  have h : C.good v := Nat.find_spec C.terminates
  ⟨2^v, C.power (2^v), h.1, Nat.succ_pos _, Nat.lt_pow_succ_log_self (by decide) _,
    (accepts_iff (by positivity : 0 < (2 : ℕ)^v) _).mp h.2⟩

end
end Lumii.PlaneCut.Reduce
