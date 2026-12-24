import Lumii.PlaneCut.Reduce.Requests
import Lumii.PlaneCut.Reduce.Height
import Lumii.PlaneCut.Construction

/-!
Charges for the mask requests made by the two passes and the final
sketch. Count a polynomial per mask plus one per request, including
requests with no masks. For the peak charge, reserve one summary per
waiting merge level, plus the largest single request.
-/

namespace Lumii.PlaneCut.Reduce
noncomputable section
open scoped Classical

variable {K : Type}

def Catalogue.volume (C : Catalogue K) (d : ℕ) (L : List K) : ℝ :=
  (1 + ((C.masks L).card : ℝ)) * (1 + (L.length : ℝ))^d

def Catalogue.factor (C : Catalogue K) (ρ d : ℕ) : ℝ :=
  (1 + (C.A : ℝ)) * C.width ρ ^ (C.h + d)

def Catalogue.total [Listing K] (C : Catalogue K) (ρ d : ℕ) (F : Finset K) : ℝ :=
  if F.Nonempty then ((C.requests ρ F).map (C.volume d)).sum else 0

def Catalogue.reserve [Listing K] (C : Catalogue K) (ρ d : ℕ) (F : Finset K) : ℝ :=
  if F.Nonempty then
    let H := Nat.clog 2 F.card
    (H : ℝ) * ((2 ^ C.mergeExp ρ H : ℕ) : ℝ) +
      (insert 0 (((C.requests ρ F).map (C.volume d)).toFinset)).max' (by simp)
  else 0

def logs (k : ℕ) := 1 + Real.log ((k : ℝ) + 1)

theorem logs_one (k : ℕ) : 1 ≤ logs k := by
  have h := Real.log_nonneg (show (1 : ℝ) ≤ k + 1 by simp)
  unfold logs
  linarith

theorem logs_absorb (k n : ℕ) :
    logs k ^ n ≤ (Real.exp 1 * n.factorial) * (1 + (k : ℝ)) := by
  have h := Real.pow_div_factorial_le_exp (logs k) (zero_le_one.trans (logs_one k)) n
  have hn : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  refine ((div_le_iff₀ hn).mp h).trans_eq ?_
  rw [logs, Real.exp_add, Real.exp_log (by positivity)]
  ring

namespace Catalogue

variable (C : Catalogue K) (ρ d : ℕ)

theorem width_nonneg : 0 ≤ C.width ρ := by unfold width; positivity
theorem factor_nonneg : 0 ≤ C.factor ρ d := by unfold factor width; positivity

theorem volume_le [Listing K] (hr : 0 < ρ) (F : Finset K) (hf : F.Nonempty)
    {L : List K} (hl : L ∈ C.requests ρ F) :
    C.volume d L ≤ C.factor ρ d * logs F.card ^ (4 * (C.h+d)) := by
  have hlen : 1 + (L.length : ℝ) ≤ C.width ρ * logs F.card ^ 4 := by
    have hn := (C.requests_spec ρ hr F hf).2 _ hl
    refine le_trans ?_ (C.width_le ρ F.card hr hf.card_pos)
    exact_mod_cast Nat.add_le_add_left hn 1
  have hm : ((C.masks L).card : ℝ) ≤ C.A * (1 + (L.length : ℝ)) ^ C.h := by
    exact_mod_cast C.size L
  have hp : (1 : ℝ) ≤ (1 + (L.length : ℝ))^C.h := one_le_pow₀ (by simp)
  calc
    _ ≤ ((1 + (C.A : ℝ)) * (1 + (L.length : ℝ))^C.h) * (1 + (L.length : ℝ))^d :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = (1 + (C.A : ℝ)) * (1 + (L.length : ℝ))^(C.h+d) := by rw [pow_add, mul_assoc]
    _ ≤ (1 + (C.A : ℝ)) * (C.width ρ * logs F.card ^ 4)^(C.h+d) := by gcongr
    _ = _ := by rw [factor, mul_pow, ← pow_mul, mul_assoc]

theorem total_le [Listing K] (hr : 0 < ρ) (F : Finset K) :
    C.total ρ d F ≤ (2 * C.factor ρ d) * ((F.card : ℝ) + 1) * logs F.card ^ (4*(C.h+d)) := by
  have hn := C.factor_nonneg ρ d
  have hp := zero_le_one.trans (logs_one F.card)
  unfold total
  split
  · rename_i hf
    let v := C.factor ρ d * logs F.card ^ (4*(C.h+d))
    have hlen : ((C.requests ρ F).length : ℝ) ≤ 2 * F.card := by
      exact_mod_cast (C.requests_spec ρ hr F hf).1.le
    have hv : 0 ≤ v := by unfold v; positivity
    have hl := List.sum_le_sum (l := C.requests ρ F) (f := C.volume d)
      (g := Function.const _ v) (fun _ hl => C.volume_le ρ d hr F hf hl)
    rw [List.map_const, List.sum_replicate, nsmul_eq_mul] at hl
    refine hl.trans ((mul_le_mul_of_nonneg_right
      (show ((C.requests ρ F).length : ℝ) ≤ 2 * (F.card + (1 : ℝ)) by linarith) hv).trans_eq ?_)
    unfold v
    ring
  · positivity

def liveFactor : ℝ :=
  2 * C.width ρ * (Real.exp 1 * Nat.factorial 5) +
    C.factor ρ d * (Real.exp 1 * Nat.factorial (4*(C.h+d)))

theorem live_nonneg : 0 ≤ C.liveFactor ρ d := by
  unfold liveFactor
  have := C.factor_nonneg ρ d
  have := C.width_nonneg ρ
  positivity

theorem reserve_le [Listing K] (hr : 0 < ρ) (F : Finset K) :
    C.reserve ρ d F ≤ C.liveFactor ρ d * (1 + (F.card : ℝ)) := by
  have hc := C.factor_nonneg ρ d
  have hw := C.width_nonneg ρ
  have hp := zero_le_one.trans (logs_one F.card)
  unfold reserve
  split
  · rename_i hf
    let H := Nat.clog 2 F.card
    have hh : (H : ℝ) ≤ 2 * logs F.card := by
      exact (le_add_of_nonneg_right zero_le_one).trans (height_le _ hf.card_pos)
    have hb : ((2 ^ C.mergeExp ρ H : ℕ) : ℝ) ≤ C.width ρ * logs F.card ^ 4 := by
      refine le_trans ?_ (C.width_le ρ _ hr hf.card_pos)
      change ((2 ^ C.mergeExp ρ H : ℕ) : ℝ) ≤ 1 + 2 * ((2 ^ C.mergeExp ρ H : ℕ) : ℝ)
      linarith [Nat.cast_nonneg (α := ℝ) (2 ^ C.mergeExp ρ H)]
    rw [liveFactor, add_mul]
    apply add_le_add
    · refine (mul_le_mul hh hb (by positivity) (by positivity)).trans ?_
      rw [mul_assoc (2 * C.width ρ)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (logs_absorb _ 5) (by positivity))
      exact le_of_eq (by ring)
    · rw [mul_assoc (C.factor ρ d)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (logs_absorb _ _) hc)
      apply Finset.max'_le
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · positivity
      obtain ⟨L, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact C.volume_le ρ d hr F hf hl
  · exact mul_nonneg (C.live_nonneg ρ d) (by positivity)

end Catalogue
end
end Lumii.PlaneCut.Reduce

namespace Lumii.PlaneCut.Construction
noncomputable section
open Trace

/-- Even charging a compression at *every* nonempty node, including
carries and leaves, gives a quadratic sum and linear peak for any fixed
polynomial per mask. This is a charge bound, not an instruction count. -/
theorem mask_budget {D : Drawing} (hd : Draws (builder D)) {S : Finset Key}
    (hp : Positive S) (hs : S.Nonempty) (d : ℕ) :
    let B := builder D
    let n := Nat.log B.ρ S.card
    B.plan.dfsWork (fun a => catalogue.total ratio d a.active) n (B.start S) ≤
      Trapezoid.workFactor B (2 * catalogue.factor ratio d) (4*(catalogue.h+d)) * (S.card : ℝ)^2 ∧
    B.plan.peak (fun a => catalogue.reserve ratio d a.active) n (B.start S) ≤
      4 * catalogue.liveFactor ratio d * S.card := by
  have hr : 0 < ratio := lt_of_lt_of_le (by decide : 0 < 2) constants.1
  exact Trapezoid.resources (builds hd) hp hs _ _ _ _ _
    (mul_nonneg (by norm_num) (catalogue.factor_nonneg ratio d))
    (catalogue.live_nonneg ratio d) (fun _ _ _ _ =>
      ⟨catalogue.total_le ratio d hr _, catalogue.reserve_le ratio d hr _⟩)

end
end Lumii.PlaneCut.Construction
