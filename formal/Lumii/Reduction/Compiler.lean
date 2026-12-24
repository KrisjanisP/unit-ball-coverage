import Lumii.Reduction.Search
import Lumii.WeightPlan
import Lumii.WeightRows

/-!
Compile a higher-dimensional search before assigning weights. A chart
adds the full-cap offset to every offer. Two banks first mask unused sides
and then group coincident circles.
-/

open Lumii.PlaneCut Lumii.WeightScript

namespace Lumii.Reduction
noncomputable section
open scoped Classical

variable {ι X : Type} [Fintype ι]

private def sumExpr (P : ι → Prop) : Expr ι :=
  Expr.sum (Finset.univ.filter P) .var

private theorem sumExpr_eval (P : ι → Prop) (w : ι → ℝ) :
    (sumExpr P).eval w = sumAt P w := by
  simp only [sumExpr, Expr.eval_sum, Expr.eval, sumAt, select, Finset.sum_filter]

private theorem sumExpr_cost (P : ι → Prop) :
    (sumExpr P).cost ≤ Fintype.card ι := by
  simp only [sumExpr, Expr.cost_sum, Expr.cost, Finset.sum_const_zero, add_zero]
  exact (Finset.card_filter_le _ _).trans Finset.card_univ.le

private def Chart.key (C : Chart ι X) (i : ι) : Key :=
  (C.center i, C.sq i)

private theorem Chart.key_pos (C : Chart ι X) : Positive (Finset.univ.image C.key) := by
  intro k hk
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
  exact C.pos i

private def Chart.mask (C : Chart ι X) : Finset (ι × Bool) :=
  Finset.univ.filter fun j => if j.2 then C.inside j.1 else C.outside j.1

def Chart.compile (C : Chart ι X) : WeightScript.Code X ι :=
  .bump (sumExpr C.full)
    (.bank C.mask (fun j => .var j.1)
      (rows C.key (plan C.put (Finset.univ.image C.key))))

theorem Chart.compile_run (C : Chart ι X) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (acc : X × ℝ) :
    C.compile.run w 0 acc = PlaneCut.best acc (C.result w) := by
  have hwire : (fun j : ι × Bool => if j ∈ C.mask then (Expr.var j.1).eval w else 0) =
      fun j => if j.2 then select C.inside w j.1 else select C.outside w j.1 := by
    funext ⟨i, s⟩
    cases s <;> simp [Chart.mask, select, Expr.eval]
  have hread : C.read w =
      Stopped.indexed Finset.univ C.key (select C.inside w) (select C.outside w) :=
    MachineCircles.answer_eq C.center C.sq (select C.inside w) (select C.outside w)
      C.pos (C.nonneg hw)
  simp only [Chart.compile, Code.run, sumExpr_eval, zero_add, hwire]
  rw [rows_run, plan_run _ _ _ _ C.key_pos]
  simp only [Chart.result, hread, Stopped.indexed]

theorem Chart.compile_cost (C : Chart ι X) :
    ((C.compile.cost : ℕ) : ℝ) ≤
      (WeightScript.planFactor + 8) * ((Fintype.card ι : ℝ) + 1)^2 := by
  have hsum := sumExpr_cost C.full
  have hmask : C.mask.card ≤ 2 * Fintype.card ι := by
    calc C.mask.card
      _ ≤ (Finset.univ : Finset (ι × Bool)).card := Finset.card_filter_le _ _
      _ = Fintype.card (ι × Bool) := Finset.card_univ
      _ = 2 * Fintype.card ι := by rw [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]
  have hrows := rows_cost C.key (plan C.put (Finset.univ.image C.key))
  have hnat : C.compile.cost ≤
      7 * Fintype.card ι + 1 + (plan C.put (Finset.univ.image C.key)).cost := by
    simp only [Chart.compile, Code.cost, Expr.cost, Finset.sum_const_zero, add_zero]
    omega
  have hk : (Finset.univ.image C.key).card ≤ Fintype.card ι :=
    Finset.card_image_le.trans Finset.card_univ.le
  have hcard : ((Finset.univ.image C.key).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast hk
  have hplan : ((plan C.put (Finset.univ.image C.key)).cost : ℝ) ≤
      WeightScript.planFactor * ((Fintype.card ι : ℝ) + 1)^2 := by
    refine (plan_cost C.put (Finset.univ.image C.key) C.key_pos).trans ?_
    exact mul_le_mul_of_nonneg_left (by gcongr) planFactor_nonneg
  have hcast : ((C.compile.cost : ℕ) : ℝ) ≤
      7 * (Fintype.card ι : ℝ) + 1 + ((plan C.put (Finset.univ.image C.key)).cost : ℝ) := by
    exact_mod_cast hnat
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι), sq_nonneg (Fintype.card ι : ℝ)]

def Search.compile : Search ι X → WeightScript.Code X ι
  | .probe x hit => .bump (sumExpr hit) (.offer x)
  | .planar C => C.compile
  | .loop first order body => .seq first.compile (.batch order fun i => (body i).compile)

omit [Fintype ι] in
private theorem batch_aux {A : Type} (L : List A) (g : A → Code X ι) (f : A → X × ℝ)
    (w : ι → ℝ) (h : ∀ a acc, (g a).run w 0 acc = best acc (f a)) (acc r : X × ℝ) :
    (Code.batch L g).run w 0 (best acc r) = best acc (scan r L f) := by
  rw [Code.run_batch, scan]
  induction L generalizing r with
  | nil => rfl
  | cons a L ih =>
    rw [List.foldl_cons, List.foldl_cons, h, best_assoc]
    exact ih (best r (f a))

theorem Search.compile_run (P : Search ι X) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (acc : X × ℝ) :
    P.compile.run w 0 acc = PlaneCut.best acc (P.run w) := by
  induction P generalizing acc with
  | probe x hit =>
    simp only [Search.compile, Code.run, sumExpr_eval, zero_add, Search.run]
  | planar C =>
    exact C.compile_run w hw acc
  | loop first order body ihf ihb =>
    simp only [Search.compile, Code.run, ihf, Search.run]
    exact batch_aux order (fun i => (body i).compile) (fun i => (body i).run w) w ihb acc
      (first.run w)

theorem Search.compile_exact (P : Search ι X) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x₀ : X) (h0 : 0 ≤ (P.run w).2) :
    P.compile.run w 0 (x₀, -1) = P.run w := by
  rw [P.compile_run w hw (x₀, -1), PlaneCut.best]
  exact ite_eq_left (by dsimp only; linarith)

/-- Give each probe a scan, each planar subproblem a quadratic allowance,
and each loop an additional scan for its header and each entry. -/
def Search.charge : Search ι X → ℕ
  | .probe _ _ => Fintype.card ι + 1
  | .planar _ => (Fintype.card ι + 1)^2
  | .loop first order body =>
    first.charge + (order.map fun i => (body i).charge + (Fintype.card ι + 1)).sum +
      (Fintype.card ι + 1)

private theorem sum_map_le {A : Type} (L : List A) (c : ℝ) (f g : A → ℕ)
    (h : ∀ a, (f a : ℝ) ≤ c * (g a : ℝ)) :
    ((L.map f).sum : ℝ) ≤ c * ((L.map g).sum : ℝ) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    exact add_le_add (h a) ih

theorem Search.compile_cost (P : Search ι X) :
    (P.compile.cost : ℝ) ≤ (WeightScript.planFactor + 8) * (P.charge : ℝ) := by
  induction P with
  | probe x hit =>
    have hsum := sumExpr_cost hit
    have hnat : (Search.probe x hit).compile.cost ≤ Fintype.card ι + 2 := by
      simp only [Search.compile, Code.cost]
      omega
    have hcast : ((Search.probe x hit).compile.cost : ℝ) ≤ (Fintype.card ι : ℝ) + 2 := by
      exact_mod_cast hnat
    simp only [Search.charge, Nat.cast_add, Nat.cast_one]
    nlinarith [planFactor_nonneg, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  | planar C =>
    simp only [Search.compile, Search.charge, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact C.compile_cost
  | loop first order body ihf ihb =>
    have hfac : 0 ≤ WeightScript.planFactor + 8 := by linarith [planFactor_nonneg]
    have hbatch : ((order.map fun i => (body i).compile.cost).sum : ℝ) ≤
        (WeightScript.planFactor + 8) *
          ((order.map fun i => (body i).charge + (Fintype.card ι + 1)).sum : ℝ) := by
      refine sum_map_le order (WeightScript.planFactor + 8) _ _ fun i => ?_
      have hstep : ((body i).charge : ℝ) ≤
          (((body i).charge + (Fintype.card ι + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right (body i).charge (Fintype.card ι + 1)
      exact (ihb i).trans (mul_le_mul_of_nonneg_left hstep hfac)
    have htail : 0 ≤ (WeightScript.planFactor + 8) * ((Fintype.card ι : ℝ) + 1) :=
      mul_nonneg hfac (by positivity)
    simp only [Search.compile, Code.cost, Code.cost_batch, Search.charge,
      Nat.cast_add, Nat.cast_one]
    rw [mul_add, mul_add]
    linarith

theorem Search.charge_map {Y : Type} (P : Search ι X) (f : X → Y) :
    (P.map f).charge = P.charge := by
  induction P with
  | probe x hit => rfl
  | planar C => rfl
  | loop first order body ihf ihb =>
    simp only [Search.map, Search.charge, ihf, ihb]

end
end Lumii.Reduction
