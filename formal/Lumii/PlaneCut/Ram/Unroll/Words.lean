import Lumii.PlaneCut.Ram.Scalar
import Lumii.PlaneCut.Wall.Rank
import Lumii.PlaneCut.Wall.Gap

/-!
Scalar syntax and geometric records for bounded unrolling. The record
constructors and guards build syntax without inspecting any real values.
-/

namespace Lumii.PlaneCut.Ram.Unroll

variable {n : ℕ}

def literal (i : ℕ) : Expr n :=
  match i with
  | 0 => .zero
  | i + 1 => .add (literal i) .one

def eqE (x y : Expr n) : Expr n := (x.weak y).both (y.weak x)

def notE (x : Expr n) : Expr n := .le .one x .zero .one

def impliesE (x y : Expr n) : Expr n := (notE x).either y

def allE {α : Type} (L : List α) (f : α → Expr n) : Expr n :=
  notE (Expr.any L fun a => notE (f a))

def chooseE (a b c : Expr n) : Expr n := .le .one a b c

@[simp] theorem val_literal (i : ℕ) (v : Fin n → ℝ) :
    (literal i).val v = (i : ℝ) := by
  induction i with
  | zero => rfl
  | succ i ih => simp [literal, Expr.val, ih, Nat.cast_succ]

@[simp] theorem yes_eqE (x y : Expr n) (v : Fin n → ℝ) :
    (eqE x y).yes v ↔ x.val v = y.val v := by
  simp only [eqE, Expr.yes_both, Expr.yes_weak]
  exact le_antisymm_iff.symm

@[simp] theorem yes_notE (x : Expr n) (v : Fin n → ℝ) :
    (notE x).yes v ↔ ¬x.yes v := by
  by_cases h : 1 ≤ x.val v <;> simp [notE, Expr.yes, Expr.val, h]

@[simp] theorem yes_impliesE (x y : Expr n) (v : Fin n → ℝ) :
    (impliesE x y).yes v ↔ (x.yes v → y.yes v) := by
  by_cases h : x.yes v <;> simp [impliesE, h]

@[simp] theorem yes_allE {α : Type} (L : List α) (f : α → Expr n) (v : Fin n → ℝ) :
    (allE L f).yes v ↔ ∀ a ∈ L, (f a).yes v := by
  simp [allE, Expr.yes_any]

open scoped Classical in
@[simp] theorem val_chooseE (a b c : Expr n) (v : Fin n → ℝ) :
    (chooseE a b c).val v = if a.yes v then b.val v else c.val v := by
  by_cases h : 1 ≤ a.val v <;> simp [chooseE, Expr.val, Expr.yes, h]

structure Site (n : ℕ) where
  x : Expr n
  y : Expr n
  r : Expr n

namespace Site

noncomputable def val (a : Site n) (v : Fin n → ℝ) : Key :=
  (point (a.x.val v) (a.y.val v), a.r.val v)

def eqE (a b : Site n) : Expr n :=
  (Unroll.eqE a.x b.x).both ((Unroll.eqE a.y b.y).both (Unroll.eqE a.r b.r))

private def lexE (x y rest : Expr n) : Expr n :=
  (x.strict y).either ((Unroll.eqE x y).both rest)

def leE (a b : Site n) : Expr n :=
  lexE a.x b.x (lexE a.y b.y (a.r.weak b.r))

@[simp] theorem yes_eqE (a b : Site n) (v : Fin n → ℝ) :
    (a.eqE b).yes v ↔ a.val v = b.val v := by
  simp [eqE, val, point, and_assoc]

@[simp] theorem yes_leE (a b : Site n) (v : Fin n → ℝ) :
    (a.leE b).yes v ↔ Listing.keyTuple (a.val v) ≤ Listing.keyTuple (b.val v) := by
  simp [leE, lexE, val, Listing.keyTuple, Prod.Lex.le_iff, point]

end Site

inductive Bound (n : ℕ) where
  | flat (y : Expr n)
  | arc (k : Site n) (upper : Bool)

namespace Bound

noncomputable def val (s : Bound n) (v : Fin n → ℝ) : Side :=
  match s with
  | .flat y => .flat (y.val v)
  | .arc k u => .arc (k.val v) u

def eqE (s t : Bound n) : Expr n :=
  match s, t with
  | .flat y, .flat z => Unroll.eqE y z
  | .flat _, .arc _ _ => .zero
  | .arc _ _, .flat _ => .zero
  | .arc k u, .arc l w => if u = w then k.eqE l else .zero

/-- In the side order, flat sides precede upper arcs, then lower arcs. -/
def leE (s t : Bound n) : Expr n :=
  match s, t with
  | .flat y, .flat z => y.weak z
  | .flat _, .arc _ _ => .one
  | .arc _ _, .flat _ => .zero
  | .arc k u, .arc l w => if u = w then k.leE l else if u then .one else .zero

private theorem not_yes_zero (v : Fin n → ℝ) : ¬(Expr.zero.yes v) := by
  simp [Expr.yes, Expr.val]

private theorem yes_one (v : Fin n → ℝ) : Expr.one.yes v := by
  simp [Expr.yes, Expr.val]

@[simp] theorem yes_eqE (s t : Bound n) (v : Fin n → ℝ) :
    (s.eqE t).yes v ↔ s.val v = t.val v := by
  cases s with
  | flat y =>
    cases t <;> simp [eqE, val, not_yes_zero]
  | arc k u =>
    cases t with
    | flat z => simp [eqE, val, not_yes_zero]
    | arc l w => cases u <;> cases w <;> simp [eqE, val, not_yes_zero]

@[simp] theorem yes_leE (s t : Bound n) (v : Fin n → ℝ) :
    (s.leE t).yes v ↔ Wall.sideTuple (s.val v) ≤ Wall.sideTuple (t.val v) := by
  cases s with
  | flat y =>
    cases t with
    | flat z => simp [leE, val, Wall.sideTuple, Prod.Lex.le_iff, ← le_iff_lt_or_eq]
    | arc l w =>
      cases w <;> norm_num [leE, val, Wall.sideTuple, Prod.Lex.le_iff, yes_one]
  | arc k u =>
    cases t with
    | flat z =>
      cases u <;> norm_num [leE, val, Wall.sideTuple, Prod.Lex.le_iff, not_yes_zero]
    | arc l w =>
      cases u <;> cases w <;>
        norm_num [leE, val, Wall.sideTuple, Prod.Lex.le_iff, yes_one, not_yes_zero]

def rad (s : Bound n) (x : Expr n) : Expr n :=
  match s with
  | .flat _ => .one
  | .arc k _ => k.r.sub (x.sub k.x).sq

def height (s : Bound n) (x : Expr n) : Expr n :=
  match s with
  | .flat y => y
  | .arc k u =>
    let sign : Expr n := if u then .one else .sub .zero .one
    k.y.add (sign.mul (s.rad x).root)

@[simp] theorem val_rad (s : Bound n) (x : Expr n) (v : Fin n → ℝ) :
    (s.rad x).val v = Wall.rad (s.val v) (x.val v) := by
  cases s <;> simp [rad, val, Site.val, Wall.rad, Expr.val, Expr.sq, point, pow_two]

@[simp] theorem val_height (s : Bound n) (x : Expr n) (v : Fin n → ℝ) :
    (s.height x).val v = (s.val v).height (x.val v) := by
  cases s with
  | flat y => rfl
  | arc k u =>
    cases u <;>
      simp [height, rad, val, Site.val, Side.height, arcPath, Expr.val, Expr.sq, point, pow_two]

end Bound

structure Frame (n : ℕ) where
  lo : Expr n
  hi : Expr n
  bottom : Bound n
  top : Bound n

structure Frame.Rep (f : Frame n) (v : Fin n → ℝ) (c : Trapezoid) : Prop where
  lo : f.lo.val v = c.band.lo
  hi : f.hi.val v = c.band.hi
  bottom : f.bottom.val v = c.bottom
  top : f.top.val v = c.top

end Lumii.PlaneCut.Ram.Unroll
