import Lumii.Driver.StepPlan

/-! Checking the prefix computation instruction by instruction includes
underflow, conditional jumps and the guards on scalar operations. -/

namespace Lumii.Driver.Addressed
open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan

private theorem logical_eq {x y : Logical} (hp : x.pc = y.pc) (hr : x.reg = y.reg)
    (hl : ∀ a, x.piles a = y.piles a) : x = y := by
  cases x
  cases y
  congr
  exact funext hl

theorem logical_spec (op : Ins) (x : Mem) : logicalAct op (view x) = view (Device.act op x) := by
  rcases x with ⟨pc, r, d, t⟩
  cases op with
  | scalar i =>
      cases i <;>
        (match d with
         | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ =>
             apply logical_eq <;> try rfl
             intro a
             cases a <;> rfl)
  | save i =>
      cases d <;> apply logical_eq <;> try rfl
      all_goals
        intro a
        cases a <;> simp [logicalAct, view, src, need, count, evaluate, insert, Device.act]
  | push a =>
      cases d <;> apply logical_eq <;> try rfl
      all_goals
        intro b
        cases b with
        | none =>
            simp [logicalAct, view, src, need, count, evaluate, insert, Device.act]
        | some b =>
            by_cases h : b = a <;>
              simp [logicalAct, view, src, need, count, evaluate, insert, Device.act, h]
  | pop a j =>
      cases h : t a <;> apply logical_eq <;>
        try solve | simp [logicalAct, view, src, need, count, evaluate, Device.act, h]
      all_goals
        intro b
        cases b with
        | none =>
            simp [logicalAct, view, src, need, count, evaluate, insert, Device.act, h]
        | some b =>
            by_cases e : b = a
            · subst b
              simp [logicalAct, view, src, need, count, evaluate, insert, Device.act, h]
            · simp [logicalAct, view, src, need, count, evaluate, insert, Device.act, h, e]
  | branch j =>
      match d with
      | [] | [_] | _ :: _ :: _ =>
          apply logical_eq <;> try rfl
          intro a
          cases a <;> simp [logicalAct, view, src, need, count, evaluate, insert, Device.act]
  | jump j =>
      apply logical_eq <;> try rfl
      intro a
      cases a <;> simp [logicalAct, view, src, need, count, evaluate, insert, Device.act]

end Lumii.Driver.Addressed
