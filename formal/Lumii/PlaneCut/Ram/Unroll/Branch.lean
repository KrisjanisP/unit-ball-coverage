import Lumii.PlaneCut.Ram.Rewrite
import Lumii.PlaneCut.Ram.Scalar

/-!
Symbolic computations over a fixed input width. Tests remain syntax until
evaluation, so the same computation can be emitted as an arithmetic tree.
-/

namespace Lumii.PlaneCut.Ram.Unroll

inductive Branch (n : ℕ) (α : Type) where
  | ret (a : α)
  | test (g : Expr n) (y z : Branch n α)

namespace Branch

variable {n : ℕ} {α β : Type}

def bind (b : Branch n α) (f : α → Branch n β) : Branch n β :=
  match b with
  | .ret a => f a
  | .test g y z => .test g (y.bind f) (z.bind f)

instance : Monad (Branch n) where
  pure := .ret
  bind := Branch.bind

open scoped Classical

noncomputable def eval (b : Branch n α) (v : Fin n → ℝ) : α :=
  match b with
  | .ret a => a
  | .test g y z => if g.yes v then y.eval v else z.eval v

@[simp] theorem eval_ret (a : α) (v : Fin n → ℝ) :
    (ret (n := n) a).eval v = a := rfl

@[simp] theorem eval_pure (a : α) (v : Fin n → ℝ) :
    (pure a : Branch n α).eval v = a := rfl

@[simp] theorem eval_test (g : Expr n) (y z : Branch n α) (v : Fin n → ℝ) :
    (test g y z).eval v = if g.yes v then y.eval v else z.eval v := rfl

@[simp] theorem eval_bind (b : Branch n α) (f : α → Branch n β) (v : Fin n → ℝ) :
    (b.bind f).eval v = (f (b.eval v)).eval v := by
  induction b with
  | ret a => rfl
  | test g y z ihy ihz =>
    by_cases h : g.yes v <;> simp [bind, h, ihy, ihz]

@[simp] theorem eval_bindM (b : Branch n α) (f : α → Branch n β) (v : Fin n → ℝ) :
    (b >>= f).eval v = (f (b.eval v)).eval v :=
  eval_bind b f v

@[simp] theorem eval_map (f : α → β) (b : Branch n α) (v : Fin n → ℝ) :
    (f <$> b).eval v = f (b.eval v) :=
  eval_bind b (fun a => ret (f a)) v

def traverse (f : α → Branch n β) : List α → Branch n (List β)
  | [] => .ret []
  | a :: L => f a >>= fun b => (b :: ·) <$> traverse f L

@[simp] theorem eval_traverse (f : α → Branch n β) (L : List α) (v : Fin n → ℝ) :
    (traverse f L).eval v = L.map (fun x => (f x).eval v) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [traverse, ih]

def keep (f : α → Expr n) : List α → Branch n (List α)
  | [] => .ret []
  | a :: L =>
    let tail := keep f L
    .test (f a) ((a :: ·) <$> tail) tail

@[simp] theorem eval_keep (f : α → Expr n) (L : List α) (v : Fin n → ℝ) :
    (keep f L).eval v = L.filter (fun x => decide ((f x).yes v)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : (f a).yes v <;> simp [keep, h, ih]

def emit (b : Branch n (Rewrite.Quad (Expr n))) : Rewrite.Tree Unit n :=
  match b with
  | .ret q => .send () q
  | .test g y z => .test g y.emit z.emit

theorem eval_emit (b : Branch n (Rewrite.Quad (Expr n))) (v : Fin n → ℝ) :
    (b.emit).eval v = ((), (b.eval v).map (fun e => e.val v)) := by
  induction b with
  | ret q => rfl
  | test g y z ihy ihz =>
    by_cases h : 1 ≤ g.val v <;> simp [emit, Rewrite.Tree.eval, Expr.yes, h, ihy, ihz]

end Branch
end Lumii.PlaneCut.Ram.Unroll
