import Lumii.PlaneCut.Ram.Boundary
import Lumii.PlaneCut.Ram.Dfs.AfterPad

/-!
The split continuation after drawing is fixed. It receives the cuts
in visit order and the child records in reverse order, without scores,
tags or per-child arguments. Charge its complete execution to the stage.
-/

namespace Lumii.PlaneCut.Ram.Dfs
noncomputable section
open Input Direct Rewrite

def sample (P : Program) (D : Block) (c : Cell) :=
  let t := P.machine.runPadded P.param.ρ (Nat.clog 2 D.data.length) D.padSorted.1
  (Reduce.Table.select c.expand P.param.ρ P.param.j t.kept t.rows).1

def drawn (P : Program) (n : ℕ) (D : Block) (c : Cell) (d b : ℝ)
    (r : Answer) (S : List ℝ) :=
  let H := sample P D c
  Boundary.ready D (Direct.cuts H c.expand) ((Wall.drawing.pieces H c.expand).map Cell.save)
    P.param.ρ n d b r S

private theorem floors (k m p u v : ℕ) :
    (m+1)*Boundary.rate k ≤ Program.splitTime k m p u v ∧
      (m+1)*(k+1) ≤ Program.splitSlots k m := by
  unfold Program.splitTime Program.splitSlots Boundary.rate
  rw [← Nat.mul_assoc (m+1),Nat.mul_assoc 32,Nat.mul_assoc 32,Nat.mul_assoc 40]
  omega

theorem drawn_run (P : Program) (n : ℕ) (D : Block) (c : Cell) (d b : ℝ)
    (r : Answer) (S : List ℝ) :
    let z := P.stage D c.expand b r
    Boundary.part.Runs (drawn P n D c d b r S) (finalStacks P.param.ρ n D d b z S)
      (Boundary.factor*z.spent) (Boundary.factor*z.space+S.length) := by
  let H := sample P D c
  let F := Direct.cuts H c.expand
  let U := (Wall.drawing.pieces H c.expand).map Cell.save
  have h := Boundary.run D F U P.param.ρ n d b r S
  refine h.mono (Nat.mul_le_mul_left _ ?_) (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
  · exact le_trans (floors _ _ _ _ _).1 ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  · exact le_trans (floors _ _ 0 0 0).2 ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

/-- Only produce an unscored drawing from the padded keys. -/
def MakesDrawing (P : Program) (p : Part) (C : ℕ) :=
  ∀ (n : ℕ) (D : Block) (c : Cell) (d b : ℝ) (r : Answer) (S : List ℝ),
    Eligible P (n+1) D c d → ¬ (D.data.length:ℝ) ≤ d/P.param.ρ →
    let z := P.stage D c.expand b r
    p.Runs (padded P.param.ρ n D c (d/P.param.ρ) b r S)
      (drawn P n D c (d/P.param.ρ) b r S) (C*z.spent) (C*z.space+S.length)

theorem MakesDrawing.afterPad {P : Program} {p : Part} {C : ℕ} (h : MakesDrawing P p C) :
    AfterPad P (p.seq Boundary.part) (C+Boundary.factor) := by
  intro n D c d b r S ha hk
  have he := h n D c d b r S ha hk
  have ht := drawn_run P n D c (d/P.param.ρ) b r S
  refine (he.join ht).mono (by rw [Nat.add_mul]) ?_
  rw [Nat.add_mul]; omega

end
end Lumii.PlaneCut.Ram.Dfs
