import Lumii.PlaneCut.Ram.Unroll.Recipe
import Lumii.PlaneCut.Ram.Unroll.Sort
import Lumii.PlaneCut.Ram.Unroll.Potential
import Lumii.PlaneCut.Ram.Generator.Table

/-!
Materialize the symbolic gates on the original slots. Each row preserves
slot order and multiplicity. The final table keeps the last occurrence
of each equal decoded row.
-/

namespace Lumii.PlaneCut.Ram.Unroll

variable {n : ℕ}

def rows (a : Trace.Recipe .direct Key) (L : List (Site n)) : Branch n (List (List (Site n))) :=
  Branch.traverse (fun g => Branch.keep (fun k => g k.channels) L)
    (gates a (L.map Site.channels))

theorem rows_correct (a : Trace.Recipe .direct Key) (L : List (Site n)) (v : Fin n → ℝ) :
    ((rows a L).eval v).map (decode v) = a.rows (decode v L) := by
  have h : List.Forall₂ (Coords v) (L.map Site.channels) (decode v L) := by
    rw [decode, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun k _ => k.coords v
  rw [rows, Branch.eval_traverse, List.map_map, Trace.Recipe.rows, ← List.forall₂_eq_eq_eq]
  refine List.rel_map ?_ (gates_correct a h)
  intro g t hg
  simp only [Function.comp_apply, Branch.eval_keep, decode, List.filter_map]
  apply congrArg (fun p : Site n → Bool => (L.filter p).map (fun k => k.val v))
  funext k
  exact Bool.eq_iff_iff.mpr (by
    simpa only [decide_eq_true_eq, Function.comp_apply] using hg _ _ (k.coords v))

private def rowEqE : List (Site n) → List (Site n) → Expr n
  | [], [] => .one
  | a :: L, b :: K => (a.eqE b).both (rowEqE L K)
  | _, _ => .zero

private theorem yes_rowEqE (v : Fin n → ℝ) (L K : List (Site n)) :
    (rowEqE L K).yes v ↔ decode v L = decode v K := by
  induction L generalizing K with
  | nil => cases K <;> simp [rowEqE, decode, Expr.yes, Expr.val]
  | cons a L ih =>
    cases K with
    | nil => simp [rowEqE, decode, Expr.yes, Expr.val]
    | cons b K =>
      change ((a.eqE b).both (rowEqE L K)).yes v ↔
        a.val v :: decode v L = b.val v :: decode v K
      simp only [Expr.yes_both, Site.yes_eqE, ih, List.cons.injEq]

def finish (a b : Trace.Recipe .direct Key) (L : List (Site n)) :
    Branch n (List (List (Site n))) := do
  let A ← rows a L
  let B ← rows b L
  Branch.dedup rowEqE (A ++ B)

open scoped Classical

theorem finish_correct (a b : Trace.Recipe .direct Key) (L : List (Site n)) (v : Fin n → ℝ) :
    ((finish a b L).eval v).map (decode v) = (a.rows (decode v L) ++ b.rows (decode v L)).dedup := by
  simp only [finish, Branch.eval_bindM, Branch.eval_dedup (yes_rowEqE v),
    List.map_append, rows_correct]

theorem finish_engine (L : List (Site n)) (v : Fin n → ℝ) :
    ((finish Trace.cellMasks.recipe Trace.pairMasks.recipe L).eval v).map (decode v) =
      (Trace.engine.finish (decode v L)).1 := by
  rw [finish_correct, Trace.engine, Generator.finish_eq, (Trace.Recipe.mergeRows_spec ..).1]

end Lumii.PlaneCut.Ram.Unroll
