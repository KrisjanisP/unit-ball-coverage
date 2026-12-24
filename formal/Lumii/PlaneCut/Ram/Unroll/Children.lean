import Lumii.PlaneCut.Ram.Unroll.Strips
import Lumii.PlaneCut.Ram.Words
import Lumii.PlaneCut.Direct.Records

/-!
Save child records as ten-word blocks. Reverse the order of the records,
but keep the words within each record in forward order.
-/

namespace Lumii.PlaneCut.Ram.Unroll

variable {n : ℕ}

private def boundWords : Bound n → Fin 4 → Expr n
  | .flat y => ![.zero, .zero, y, .zero]
  | .arc k u => ![if u then .one else .sub .zero .one, k.x, k.y, k.r]

private def sideWords (s : Side) : Fin 4 → ℝ :=
  ![Conflict.sign s, Conflict.centre s 0, Conflict.centre s 1, Conflict.rad s]

private def cellShape {α β : Type} (words : β → Fin 4 → α)
    (z : (β × β) × (α × α)) : Fin 10 → α :=
  ![z.2.1, z.2.2, words z.1.1 0, words z.1.1 1, words z.1.1 2, words z.1.1 3,
    words z.1.2 0, words z.1.2 1, words z.1.2 2, words z.1.2 3]

/-- The child count and the symbolic tape of saved records. -/
def Frame.children (f : Frame n) (L : List (Site n)) : Branch n (ℕ × List (Expr n)) :=
  match L with
  | [] => .ret (1, List.ofFn (cellShape boundWords ((f.bottom, f.top), f.lo, f.hi)))
  | _ :: _ =>
    let A := Batch.plain L
    (fun Z => (Z.length, Z.reverse.flatMap fun z => List.ofFn (cellShape boundWords z))) <$>
      (f.faces A).ordered (lexPair (lexPair Bound.leE Bound.leE) (lexPair Expr.weak Expr.weak))

private theorem val_boundWords (v : Fin n → ℝ) (s : Bound n) (i : Fin 4) :
    (boundWords s i).val v = sideWords (s.val v) i := by
  cases s with
  | flat y =>
    fin_cases i <;> rfl
  | arc k u =>
    cases u <;> fin_cases i <;> first | rfl | simp [boundWords, sideWords, Bound.val,
      Conflict.sign, Expr.val]

private theorem val_cellShape (v : Fin n → ℝ) (z : (Bound n × Bound n) × XY n) :
    (fun e => e.val v) ∘ cellShape boundWords z =
      cellShape sideWords (Prod.map (Prod.map (fun b => b.val v) (fun b => b.val v))
        (Prod.map (fun x => x.val v) (fun x => x.val v)) z) := by
  funext i
  fin_cases i <;> first | rfl | exact val_boundWords _ _ _

theorem Frame.Rep.children {f : Frame n} {v : Fin n → ℝ} {c : Trapezoid}
    {L : List (Site n)} {H : Finset Key} (h : f.Rep v c)
    (ha : (Batch.plain L).Rep v (fun k => k.val v) H) :
    let z := (f.children L).eval v
    let U := (Wall.drawing.pieces H c).map Direct.Cell.save
    z.1 = U.length ∧ z.2.map (fun e => e.val v) = flatten cellWords U.reverse := by
  cases L with
  | nil =>
    have he : H = ∅ := by
      ext k
      simp [ha k, Batch.plain]
    simp only [Frame.children, Branch.eval_ret, he, Wall.drawing, flatten, List.map_ofFn,
      val_cellShape]
    rw [Prod.map, Prod.map, Prod.map, h.lo, h.hi, h.bottom, h.top]
    exact ⟨rfl, rfl⟩
  | cons k L =>
    have he : H ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp ⟨k.val v, (ha _).mpr
        ⟨(.one, k), by simp [Batch.plain], by simp [Expr.yes, Expr.val]⟩⟩
    have hr := (h.faces ha).records
      (yes_lexPair (yes_lexPair (yes_rankBound v) (yes_rankBound v))
        (yes_lexPair (yes_rankReal v) (yes_rankReal v)))
    simp only [Frame.children, Branch.eval_map, Wall.drawing, ite_eq_right he, Wall.children,
      Wall.emit]
    constructor
    · simpa only [List.length_map] using congrArg List.length hr
    · simp only [List.map_flatMap, List.map_ofFn, val_cellShape, flatten]
      rw [← List.flatMap_map _ (fun z => List.ofFn (cellShape sideWords z)), List.map_reverse, hr]
      simp only [← List.map_reverse, List.flatMap_map]
      rfl

end Lumii.PlaneCut.Ram.Unroll
