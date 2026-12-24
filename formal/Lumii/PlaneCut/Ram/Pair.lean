import Lumii.PlaneCut.Ram.Scalar

/-! Fixed-width scalar programs for the raw pair contacts. -/

open Lumii.SphereChart

namespace Lumii.PlaneCut.Ram.Pair
noncomputable section

/-- Two centre coordinates and a squared radius for each key. -/
def input (a b : Key) : Fin 6 → ℝ :=
  ![a.1 0, a.1 1, a.2, b.1 0, b.1 1, b.2]

private def x : Expr 6 := .load 0
private def y : Expr 6 := .load 1
private def r : Expr 6 := .load 2
private def bx : Expr 6 := .load 3
private def by' : Expr 6 := .load 4
private def br : Expr 6 := .load 5

private def dx : Expr 6 := bx.sub x
private def dy : Expr 6 := by'.sub y
private def z : Expr 6 := dx.sq.add dy.sq
private def t : Expr 6 := ((r.sub br).add z).div ((Expr.one.add .one).mul z)
private def D : Expr 6 := (r.div z).sub t.sq

/-- One exactly when the centres differ and the discriminant is nonnegative. -/
def valid : Expr 6 :=
  (((x.strict bx).either (bx.strict x)).either
    ((y.strict by').either (by'.strict y))).both (.weak .zero D)

private def rootD : Expr 6 := D.root
private def cx : Expr 6 := x.add (t.mul dx)
private def cy : Expr 6 := y.add (t.mul dy)
private def ox : Expr 6 := rootD.mul (Expr.zero.sub dy)
private def oy : Expr 6 := rootD.mul dx

def px : Expr 6 := cx.add ox
def py : Expr 6 := cy.add oy
def mx : Expr 6 := cx.sub ox
def my : Expr 6 := cy.sub oy

private theorem val_dx (v : Fin 6 → ℝ) : dx.val v = v 3 - v 0 := rfl

private theorem val_dy (v : Fin 6 → ℝ) : dy.val v = v 4 - v 1 := rfl

private theorem val_z (v : Fin 6 → ℝ) :
    z.val v = (dx.val v)^2 + (dy.val v)^2 := by
  simp only [z, Expr.sq, Expr.val, pow_two]

private theorem val_t (v : Fin 6 → ℝ) :
    t.val v = (v 2 - v 5 + z.val v) / (2 * z.val v) := by
  simp only [t, r, br, Expr.val, one_add_one_eq_two]

private theorem val_D (v : Fin 6 → ℝ) :
    D.val v = v 2 / z.val v - (t.val v)^2 := by
  simp only [D, r, Expr.sq, Expr.val, pow_two]

private theorem val_px (v : Fin 6 → ℝ) :
    px.val v = v 0 + t.val v * dx.val v + Real.sqrt (D.val v) * (-dy.val v) := by
  simp only [px, cx, ox, rootD, x, Expr.val, zero_sub]

private theorem val_py (v : Fin 6 → ℝ) :
    py.val v = v 1 + t.val v * dy.val v + Real.sqrt (D.val v) * dx.val v := by
  simp only [py, cy, oy, rootD, y, Expr.val]

private theorem val_mx (v : Fin 6 → ℝ) :
    mx.val v = v 0 + t.val v * dx.val v - Real.sqrt (D.val v) * (-dy.val v) := by
  simp only [mx, cx, ox, rootD, x, Expr.val, zero_sub]

private theorem val_my (v : Fin 6 → ℝ) :
    my.val v = v 1 + t.val v * dy.val v - Real.sqrt (D.val v) * dx.val v := by
  simp only [my, cy, oy, rootD, y, Expr.val]

private theorem yes_valid (a b : Key) :
    valid.yes (input a b) ↔
      ¬ (a.1 0 = b.1 0 ∧ a.1 1 = b.1 1) ∧ 0 ≤ D.val (input a b) := by
  simp only [valid, Expr.yes_both, Expr.yes_either, Expr.yes_strict, Expr.yes_weak,
    x, y, bx, by', Expr.val, lt_or_lt_iff_ne, not_and_or]
  rfl

/-- Run the validity program before evaluating the two contact points. -/
def contacts (a b : Key) : List Plane :=
  let v := input a b
  if 1 ≤ valid.compute v then
    letI := Direct.planeDecEq
    [point (px.compute v) (py.compute v), point (mx.compute v) (my.compute v)].dedup
  else []

theorem contacts_eq (a b : Key) : contacts a b = Direct.pair a b := by
  unfold contacts
  simp only [Expr.compute_eq]
  have hv : (1 ≤ valid.val (input a b)) ↔
      ¬ (a.1 0 = b.1 0 ∧ a.1 1 = b.1 1) ∧ 0 ≤ D.val (input a b) := yes_valid a b
  simp only [hv]
  by_cases h : a.1 0 = b.1 0 ∧ a.1 1 = b.1 1
  · simp [Direct.pair, h]
  · simp only [Direct.pair, h, ite_false, not_false_eq_true, true_and]
    split
    · rename_i hD
      have hD' : ¬ D.val (input a b) < 0 := not_lt.mpr hD
      rw [val_D, val_t, val_z, val_dx, val_dy] at hD'
      erw [ite_eq_right hD']
      simp only [val_px, val_py, val_mx, val_my, val_D, val_t, val_z, val_dx, val_dy]
      rfl
    · rename_i hD
      have hD' : D.val (input a b) < 0 := not_le.mp hD
      rw [val_D, val_t, val_z, val_dx, val_dy] at hD'
      erw [ite_eq_left hD']

/-- All five scalar programs; the final threshold and two-point deduplication
are outside this count. -/
def work : ℕ :=
  valid.code.length + px.code.length + py.code.length + mx.code.length + my.code.length

theorem work_eq : work = 729 := by
  rw [work, Expr.code_length, Expr.code_length, Expr.code_length, Expr.code_length,
    Expr.code_length]
  decide

end
end Lumii.PlaneCut.Ram.Pair
