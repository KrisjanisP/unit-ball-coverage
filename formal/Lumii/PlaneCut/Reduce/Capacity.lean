import Lumii.PlaneCut.Reduce.Catalogue

/-! Integer capacities for the root and the intermediate merge tree. -/

namespace Lumii.PlaneCut.Reduce
noncomputable section
variable {K : Type*}

def Catalogue.rootExp (C : Catalogue K) (ρ : ℕ) := Nat.clog 2 (C.limit + (128 * ρ)^4)
def Catalogue.mergeExp (C : Catalogue K) (ρ H : ℕ) := C.rootExp ρ + 4 * Nat.clog 2 (H+1)
def Catalogue.scale (C : Catalogue K) := 2 * (C.limit + 128^4)

private theorem pow_clog_upper (n : ℕ) (hn : 0 < n) : 2 ^ Nat.clog 2 n ≤ 2*n := by
  by_cases h : n = 1
  · subst n; norm_num
  · have hn' : 1 < n := by omega
    have hc := Nat.clog_pos (by decide : 1 < 2) hn'
    have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn'
    have he : Nat.clog 2 n - 1 + 1 = Nat.clog 2 n := Nat.sub_add_cancel hc
    have hp' : 2 ^ (Nat.clog 2 n - 1) < n := by simpa [Nat.pred_eq_sub_one] using hp
    have heq : 2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n - 1) * 2 := by
      calc
        _ = 2 ^ (Nat.clog 2 n - 1 + 1) := congrArg (2 ^ ·) he.symm
        _ = _ := pow_succ _ _
    nlinarith

theorem Catalogue.capacity_spec (C : Catalogue K) (ρ H : ℕ) (hr : 0 < ρ) :
    let a := C.rootExp ρ; let b := C.mergeExp ρ H
    C.limit ≤ 2^a ∧ 2^a ≤ C.scale * ρ^4 ∧ 2^a ≤ 2^b ∧
      2^b ≤ 2^a * (2*(H+1))^4 ∧
      (H : ℝ) * err (2^b) + 7 * err (2^a) ≤ 1 / (16 * (ρ : ℝ)) := by
  dsimp only
  let a := C.rootExp ρ
  let q := Nat.clog 2 (H+1)
  have hroot : C.limit + (128*ρ)^4 ≤ 2^a := Nat.le_pow_clog (by decide) _
  have hrootup : 2^a ≤ 2 * (C.limit + (128*ρ)^4) := pow_clog_upper _ (by positivity)
  have hρ : 1 ≤ ρ^4 := one_le_pow₀ hr
  have hscale : 2^a ≤ C.scale * ρ^4 := by
    unfold Catalogue.scale
    rw [mul_pow] at hrootup
    nlinarith
  have hq : H+1 ≤ 2^q := Nat.le_pow_clog (by decide) _
  have hqup : 2^q ≤ 2*(H+1) := pow_clog_upper _ (by omega)
  have hb : 2^(C.mergeExp ρ H) = 2^a * (2^q)^4 := by
    dsimp [Catalogue.mergeExp, a, q]
    rw [pow_add, mul_comm 4, pow_mul]
  have hbLo : (128*ρ*(H+1))^4 ≤ 2^(C.mergeExp ρ H) := by
    rw [hb, mul_pow]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hq _)
  have hbHi : 2^(C.mergeExp ρ H) ≤ 2^a * (2*(H+1))^4 := by
    rw [hb]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqup _)
  have haerr := err_of_pow (m := 128*ρ) (n := 2^a) (by positivity) (by omega)
  have hberr := err_of_pow (m := 128*ρ*(H+1)) (n := 2^(C.mergeExp ρ H)) (by positivity) hbLo
  have hrR : (0 : ℝ) < ρ := by exact_mod_cast hr
  have hHR : (0 : ℝ) ≤ H := by positivity
  have hH1 : (0 : ℝ) < (H:ℝ)+1 := by positivity
  have hmul : (H : ℝ) * err (2^(C.mergeExp ρ H)) ≤ 1 / (128*(ρ:ℝ)) := by
    calc
      _ ≤ (H:ℝ) * (1 / ((128*ρ*(H+1):ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hberr hHR
      _ ≤ 1 / (128*(ρ:ℝ)) := by push_cast; field_simp; nlinarith
  have herr : 7 * err (2^a) ≤ 7 / (128*(ρ:ℝ)) := by
    calc
      _ ≤ 7 * (1 / ((128*ρ:ℕ) : ℝ)) := by gcongr
      _ = _ := by push_cast; ring
  change C.limit ≤ 2^a ∧ 2^a ≤ C.scale * ρ^4 ∧ 2^a ≤ 2^(C.mergeExp ρ H) ∧
    2^(C.mergeExp ρ H) ≤ 2^a * (2*(H+1))^4 ∧ _
  refine ⟨by omega, hscale, ?_, hbHi, ?_⟩
  · rw [hb]; nlinarith [Nat.one_le_pow 4 (2^q) (by positivity)]
  · change (H : ℝ) * err (2^(C.mergeExp ρ H)) + 7 * err (2^a) ≤ _
    have : 0 < 128 * (ρ:ℝ) := by positivity
    have hid : 1 / (128 * (ρ:ℝ)) + 7 / (128 * (ρ:ℝ)) = 1 / (16 * (ρ:ℝ)) := by ring
    linarith

end
end Lumii.PlaneCut.Reduce
