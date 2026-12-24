import Lumii.PlaneCut.Ram.Peak

/-!
Use the same cell input layout for midpoint probes, membership in the
open cell, and the conflict test. The last three inputs are unused when
computing the probe, so the current row supplies them without a search.
-/

open Lumii.SphereChart
namespace Lumii.PlaneCut.Ram.Conflict
noncomputable section

/-- Midpoint abscissa. -/
def first : E := .div (.add (.load 0) (.load 1)) (.add .one .one)
def second : E := .div (.add (bottom.ordinate first) (top.ordinate first)) (.add .one .one)

def probe (c : Trapezoid) (k : Key) :=
  point (first.compute (input c k)) (second.compute (input c k))

theorem probe_eq (c : Trapezoid) (k : Key) : probe c k = c.band.probe := by
  have h : first.val (input c k) = (c.band.lo + c.band.hi)/2 := by
    simp only [first,Expr.val,one_add_one_eq_two]; rfl
  simp only [probe,Expr.compute_eq,second,Expr.val,lower,upper,h,one_add_one_eq_two,Band.probe]

def inside : E :=
  .both (.strict (.load 0) z.1) (.both (.strict z.1 (.load 1))
    (.both (.strict (bottom.ordinate z.1) z.2) (.strict z.2 (top.ordinate z.1))))

def member (c : Trapezoid) (x : Plane) := decide (1 ≤ inside.compute (input c (x,0)))

theorem member_iff (c : Trapezoid) (x : Plane) :
    member c x = true ↔ x ∈ c.band.region := by
  rw [member,decide_eq_true_eq,Expr.compute_eq]
  change inside.yes (input c (x,0)) ↔ _
  simp only [inside,Expr.yes_both,Expr.yes_strict,lower,upper]
  rfl

theorem probe_cost : first.code.length + second.code.length = 64 ∧
    max first.peak second.peak = 8 := by
  simp only [Expr.code_length]; decide

theorem member_cost : inside.code.length = 55 ∧ inside.peak = 12 := by
  rw [Expr.code_length]; decide

end
end Lumii.PlaneCut.Ram.Conflict
