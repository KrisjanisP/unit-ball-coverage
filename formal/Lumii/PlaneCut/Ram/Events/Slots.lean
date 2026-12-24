import Lumii.PlaneCut.Weighted.Stage
import Lumii.PlaneCut.Ram.Wide

/-! Two scalar candidate slots for a saved edge and one row key. -/

open Lumii.SphereChart

namespace Lumii.PlaneCut.Ram.Events
noncomputable section

def input (z : Direct.Segment) (k : Key) : Fin 9 → ℝ :=
  Fin.append (cutWords (.edge z)) ![k.1 0,k.1 1,k.2]

private def wallWires : Fin 6 → Expr 9 :=
  ![.load 1,.load 4,.load 5,.load 6,.load 7,.load 8]

private def pairWires : Fin 6 → Expr 9 :=
  ![.load 1,.load 2,.load 3,.load 6,.load 7,.load 8]

private def arcX (u : Bool) : Expr 9 :=
  (if u then Pair.px else Pair.mx).plug pairWires

private def arcY (u : Bool) : Expr 9 :=
  (if u then Pair.py else Pair.my).plug pairWires

private def acceptWires (u : Bool) : Fin 8 → Expr 9 :=
  ![arcX u,.load 4,.load 5,.load 1,.load 2,.load 3,.sub (.load 0) (.add .one .one),arcY u]

def keep (u : Bool) : Expr 9 :=
  .le (.load 0) .one ((Edge.wallTest u).plug wallWires)
    ((Pair.valid.plug pairWires).both (Edge.acceptExpr.plug (acceptWires u)))

def time (u : Bool) : Expr 9 :=
  .le (.load 0) .one ((Edge.wallRoot u).plug wallWires) (arcX u)

def slots (v : Fin 9 → ℝ) : List ℝ :=
  let one := fun u => if 1 ≤ (keep u).val v then [(time u).val v] else []
  (one true ++ one false).dedup

private theorem branch_val (a b : Expr 9) (v : Fin 9 → ℝ) :
    (Expr.le (.load 0) .one a b).val v = if v 0 ≤ 1 then a.val v else b.val v := rfl

private theorem wallWires_val (x l r : ℝ) (h : l < r) (k : Key) :
    (fun i => (wallWires i).val (input (.wall x l r h) k)) = Edge.wallInput x l r k := by
  funext i; fin_cases i <;> rfl

private theorem pairWires_val (s : Key) (b : Bool) (l r : ℝ) (h : l < r) (hd) (k : Key) :
    (fun i => (pairWires i).val (input (.arc s b l r h hd) k)) = Pair.input s k := by
  funext i; fin_cases i <;> rfl

private def arcPoint (u : Bool) (s k : Key) : Plane :=
  let w := Pair.input s k
  point ((if u then Pair.px else Pair.mx).val w) ((if u then Pair.py else Pair.my).val w)

private theorem acceptWires_val (u : Bool) (s : Key) (b : Bool) (l r : ℝ)
    (h : l < r) (hd) (k : Key) :
    (fun i => ((acceptWires u) i).val (input (.arc s b l r h hd) k)) =
      Edge.acceptInput s b l r (arcPoint u s k) := by
  funext i
  fin_cases i
  · change (arcX u).val _ = arcPoint u s k 0
    rw [arcX, Expr.val_plug, pairWires_val]; rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change ((if b then 3 else 2) : ℝ) - (1 + 1) = if b then 1 else 0
    cases b <;> norm_num
  · change (arcY u).val _ = arcPoint u s k 1
    rw [arcY, Expr.val_plug, pairWires_val]; rfl

private theorem arc_tag (s : Key) (b : Bool) (l r : ℝ) (h : l < r) (hd) (k : Key) :
    ¬ input (.arc s b l r h hd) k 0 ≤ 1 := by
  change ¬ ((if b then 3 else 2) : ℝ) ≤ 1
  cases b <;> norm_num

private theorem arc_keep (u : Bool) (s : Key) (b : Bool) (l r : ℝ) (h : l < r) (hd)
    (k : Key) :
    (1 ≤ (keep u).val (input (.arc s b l r h hd) k)) ↔
      1 ≤ Pair.valid.val (Pair.input s k) ∧ Edge.accept s b l r (arcPoint u s k) = true := by
  have ha : Edge.accept s b l r (arcPoint u s k) =
      decide (1 ≤ Edge.acceptExpr.compute (Edge.acceptInput s b l r (arcPoint u s k))) := rfl
  rw [keep, branch_val, ite_eq_right (arc_tag s b l r h hd k)]
  change ((Pair.valid.plug pairWires).both (Edge.acceptExpr.plug (acceptWires u))).yes _ ↔ _
  rw [Expr.yes_both]
  simp only [Expr.yes, Expr.val_plug, pairWires_val, acceptWires_val, ha,
    decide_eq_true_eq, Expr.compute_eq]

private theorem arc_time (u : Bool) (s : Key) (b : Bool) (l r : ℝ) (h : l < r) (hd)
    (k : Key) :
    (time u).val (input (.arc s b l r h hd) k) = arcPoint u s k 0 := by
  rw [time, branch_val, ite_eq_right (arc_tag s b l r h hd k), arcX, Expr.val_plug, pairWires_val]
  rfl

/-- Equal raw points have the same acceptance and time, so deduplication
can wait until after projecting to times. -/
private theorem dedup_filter_pair {α β : Type} [DecidableEq α] [DecidableEq β]
    (p q : α) (f : α → Bool) (g : α → β) :
    ((([p,q].dedup.filter f).map g).dedup) =
      ((if f p then [g p] else []) ++ (if f q then [g q] else [])).dedup := by
  by_cases h : p = q
  · subst q
    cases hp : f p <;> simp [hp]
  · cases hp : f p <;> cases hq : f q <;> simp [List.dedup_cons, h, hp, hq]

private theorem arc_list (s : Key) (b : Bool) (l r : ℝ) (k : Key) :
    let one := fun u =>
      if 1 ≤ Pair.valid.val (Pair.input s k) ∧ Edge.accept s b l r (arcPoint u s k) = true then
        [arcPoint u s k 0]
      else []
    (one true ++ one false).dedup =
      (((Pair.contacts s k).filter (Edge.accept s b l r)).map (fun p => p 0)).dedup := by
  simp only [Pair.contacts, Expr.compute_eq]
  by_cases hv : 1 ≤ Pair.valid.val (Pair.input s k)
  · simp only [hv, true_and, ite_true]
    exact (@dedup_filter_pair Plane ℝ Direct.planeDecEq _ (arcPoint true s k) (arcPoint false s k)
      (Edge.accept s b l r) (fun p => p 0)).symm
  · simp [hv]

theorem slots_eq (z : Direct.Segment) (k : Key) : slots (input z k) = Ram.hits z k := by
  cases z with
  | wall x l r h =>
    let v := input (.wall x l r h) k
    let w := Edge.wallInput x l r k
    have ht : v 0 ≤ 1 := le_rfl
    have hw : (fun i => (wallWires i).val v) = w := wallWires_val x l r h k
    have hone (u : Bool) :
        (if 1 ≤ (keep u).val v then [(time u).val v] else []) =
          (if decide (1 ≤ (Edge.wallTest u).compute w) then [(Edge.wallRoot u).compute w]
           else []) := by
      simp only [keep, time, branch_val, ht, ite_true, Expr.val_plug, hw,
        Expr.compute_eq, decide_eq_true_eq]
    change slots v = Edge.wall x l r k
    simp only [slots, hone]
    rfl
  | arc s b l r h hd =>
    simpa only [slots, arc_keep, arc_time, Ram.hits] using arc_list s b l r k

end
end Lumii.PlaneCut.Ram.Events
