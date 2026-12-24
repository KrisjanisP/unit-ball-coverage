import Lumii.PlaneCut.Weighted.Stage

/-! Evaluate the point and a row's payment at a packed edge parameter. -/

namespace Lumii.PlaneCut.Ram.Events
noncomputable section

def pointInput (z : Direct.Segment) (t : ℝ) : Fin 7 → ℝ :=
  Fin.append (cutWords (.edge z)) ![t]

def xAt : Expr 7 := .le (.load 0) .one (.load 1) (.load 6)

private def ordinateWires : Fin 5 → Expr 7 :=
  ![.load 6,.load 1,.load 2,.load 3,.sub (.load 0) (.add .one .one)]

def yAt : Expr 7 :=
  .le (.load 0) .one (.load 6) (Edge.ordinateExpr.plug ordinateWires)

private theorem arcTag (u : Bool) : ¬ (if u then (3 : ℝ) else 2) ≤ 1 := by
  cases u <;> norm_num

theorem xAt_eq (z : Direct.Segment) (t : ℝ) :
    xAt.val (pointInput z t) = Ram.path z t 0 := by
  cases z with
  | wall x =>
    change (if (1 : ℝ) ≤ 1 then x else t) = x
    rw [ite_eq_left le_rfl]
  | arc k u =>
    change (if (if u then (3 : ℝ) else 2) ≤ 1 then k.1 0 else t) = t
    rw [ite_eq_right (arcTag u)]

theorem yAt_eq (z : Direct.Segment) (t : ℝ) :
    yAt.val (pointInput z t) = Ram.path z t 1 := by
  cases z with
  | wall x lo hi h =>
    change (if (1 : ℝ) ≤ 1 then t else
      (Edge.ordinateExpr.plug ordinateWires).val (pointInput (.wall x lo hi h) t)) = t
    rw [ite_eq_left le_rfl]
  | arc k u lo hi h hd =>
    change (if (if u then (3 : ℝ) else 2) ≤ 1 then t else
      (Edge.ordinateExpr.plug ordinateWires).val (pointInput (.arc k u lo hi h hd) t)) =
      Edge.ordinate k u t
    rw [ite_eq_right (arcTag u),Expr.val_plug,Edge.ordinate,Expr.compute_eq]
    apply congrArg Edge.ordinateExpr.val
    funext i
    fin_cases i <;> try rfl
    change (if u then (3 : ℝ) else 2) - (1 + 1) = (if u then 1 else 0)
    cases u <;> norm_num

private def liftPoint (e : Expr 7) : Expr 12 :=
  e.plug (fun i => .load (i.castAdd 5))

private theorem liftPoint_val (e : Expr 7) (v : Fin 7 → ℝ) (w : Fin 5 → ℝ) :
    (liftPoint e).val (Fin.append v w) = e.val v := by
  rw [liftPoint,Expr.val_plug]
  apply congrArg e.val
  funext i
  exact Fin.append_left v w i

private def payWires : Fin 7 → Expr 12 :=
  ![.load 7,.load 8,.load 9,.load 10,.load 11,liftPoint xAt,liftPoint yAt]

def payAt : Expr 12 := payExpr.plug payWires

theorem payAt_eq (z : Direct.Segment) (t : ℝ) (r : Input.Row) :
    payAt.val (Fin.append (pointInput z t) (rowWords r)) = Ram.pay r (Ram.path z t) := by
  rw [payAt,Expr.val_plug,Ram.pay,Expr.compute_eq]
  apply congrArg payExpr.val
  funext i
  fin_cases i <;> try rfl
  · change (liftPoint xAt).val _ = Ram.path z t 0
    rw [liftPoint_val,xAt_eq]
  · change (liftPoint yAt).val _ = Ram.path z t 1
    rw [liftPoint_val,yAt_eq]

end
end Lumii.PlaneCut.Ram.Events
