import Lumii.PlaneCut.Ram.Stack
import Lumii.PlaneCut.Input
import Lumii.PlaneCut.Direct.Records

/-!
Fixed-width scalar inputs and closed-side scoring. An instruction reads
one array position or operates on the top of the stack. The array slots
are independent of any previous caller.
-/

open Lumii.SphereChart
namespace Lumii.PlaneCut.Ram
noncomputable section
open Input Direct

namespace Expr
variable {n : ℕ}

/-- Calculate the instruction count without constructing the instruction list. -/
def steps : Expr n → ℕ
  | .load _ | .zero | .one => 1
  | .add a b | .sub a b | .mul a b | .div a b => a.steps + b.steps + 1
  | .root a => a.steps + 1
  | .le a b c d => a.steps + b.steps + c.steps + d.steps + 1

theorem code_length (e : Expr n) : e.code.length = e.steps := by
  induction e <;> simp [steps,code,add_assoc, *]

def sq (x : Expr n) := x.mul x
def dist (x y a b : Expr n) := (x.sub a).sq.add (y.sub b).sq

theorem val_dist (x y a b : Expr n) (v : Fin n → ℝ) :
    (dist x y a b).val v = (x.val v - a.val v)^2 + (y.val v - b.val v)^2 := by
  simp only [dist,sq,val,pow_two]

/-- A Boolean output is true at one and false at zero. -/
def yes (p : Expr n) (v : Fin n → ℝ) := 1 ≤ p.val v

def weak (a b : Expr n) : Expr n := .le a b .one .zero
def strict (a b : Expr n) : Expr n := .le b a .zero .one
def both (a b : Expr n) : Expr n := .le .one a b .zero
def either (a b : Expr n) : Expr n := .le .one a .one b

@[simp] theorem yes_weak (a b : Expr n) (v : Fin n → ℝ) :
    (weak a b).yes v ↔ a.val v ≤ b.val v := by
  by_cases h : a.val v ≤ b.val v <;> simp [yes,weak,val,h]

@[simp] theorem yes_strict (a b : Expr n) (v : Fin n → ℝ) :
    (strict a b).yes v ↔ a.val v < b.val v := by
  simp only [yes,strict,val,← not_le]; split <;> simp_all

@[simp] theorem yes_both (a b : Expr n) (v : Fin n → ℝ) :
    (both a b).yes v ↔ a.yes v ∧ b.yes v := by
  by_cases h : 1 ≤ a.val v <;> simp [yes,both,val,h]

@[simp] theorem yes_either (a b : Expr n) (v : Fin n → ℝ) :
    (either a b).yes v ↔ a.yes v ∨ b.yes v := by
  by_cases h : 1 ≤ a.val v <;> simp [yes,either,val,h]

def any {α : Type} (L : List α) (f : α → Expr n) : Expr n :=
  L.foldr (fun a z => (f a).either z) .zero

theorem yes_any {α : Type} (L : List α) (f : α → Expr n) (v : Fin n → ℝ) :
    (any L f).yes v ↔ ∃ a ∈ L, (f a).yes v := by
  induction L with
  | nil => simp [yes,any,val]
  | cons a L ih =>
    change ((f a).either (any L f)).yes v ↔ _
    simp only [yes_either,ih,List.mem_cons]
    aesop

end Expr

def rowWords (r : Row) : Fin 5 → ℝ := ![r.key.1 0,r.key.1 1,r.key.2,r.inside,r.outside]

theorem rowWords_injective : Function.Injective rowWords := by
  rintro ⟨⟨a,r⟩,i,o⟩ ⟨⟨b,s⟩,j,p⟩ h
  have hx : a 0 = b 0 := congrFun h 0
  have hy : a 1 = b 1 := congrFun h 1
  have hr : r = s := congrFun h 2
  have hi : i = j := congrFun h 3
  have ho : o = p := congrFun h 4
  rw [(plane_eq_iff _ _).mpr ⟨hx,hy⟩,hr,hi,ho]

/-- Five row fields followed by the two query coordinates. -/
def payInput (r : Row) (x : Plane) : Fin 7 → ℝ :=
  ![r.key.1 0,r.key.1 1,r.key.2,r.inside,r.outside,x 0,x 1]

def payExpr : Expr 7 :=
  let d : Expr 7 := .dist (.load 5) (.load 6) (.load 0) (.load 1)
  .add (.le d (.load 2) (.load 3) .zero) (.le (.load 2) d (.load 4) .zero)

theorem pay_size : payExpr.code.length = 39 := by rw [Expr.code_length]; decide

def pay (r : Row) (x : Plane) := payExpr.compute (payInput r x)

theorem pay_eq (r : Row) (x : Plane) :
    pay r x =
      (if ‖x - r.key.1‖^2 ≤ r.key.2 then r.inside else 0) +
      (if r.key.2 ≤ ‖x - r.key.1‖^2 then r.outside else 0) := by
  rw [pay,Expr.compute_eq,norm_sq_plane]
  simp only [payExpr,Expr.val,Expr.val_dist,PiLp.sub_apply]
  rfl

theorem pay_stack (r : Row) (x : Plane) :
    run (payInput r x) payExpr.code [] = some [pay r x] ∧
      ∀ p : List (Inst 7), p <+: payExpr.code →
        ∃ s, run (payInput r x) p [] = some s ∧ s.length ≤ 39 := by
  rw [pay,Expr.compute_eq,Expr.run_code,← pay_size]
  exact ⟨rfl,fun p hp => by simpa using payExpr.prefix_bound (payInput r x) [] p hp⟩

end
end Lumii.PlaneCut.Ram
