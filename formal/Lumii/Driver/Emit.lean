import Lumii.Driver.Build.Flow
import Lumii.Driver.Stream

/-! Read flags in reverse order. The decremented counter is the original
zero-based label, so pushing only hits leaves their labels in increasing order. -/

open Lumii.PlaneCut.Ram
open Lumii.PlaneCut.Ram.Rewrite hiding emit

namespace Lumii.Driver
noncomputable section

def emit : List Bool → List ℝ
  | [] => []
  | f :: l => emit l ++ (if f then [(l.length : ℝ)] else [])

private def emitRule : Rule Unit :=
  ⟨1, 0, 1, 0, .test (.weak .one (.load 0))
    (.send () ⟨[.load 1], [.load 1], [], []⟩)
    (.send () ⟨[.load 1], [], [], []⟩)⟩

def emitCode := (Part.line emitRule).times

private theorem emitRule_eval (n : ℝ) (f : Bool) :
    emitRule.eval (ports n () f ()) = ((), ⟨[n], if f then [n] else [], [], []⟩) := by
  have he : (Expr.weak .one (.load (0 : Fin 2))).yes ((ports n () f ()).inputs 2) ↔
      f = true := by
    rw [Expr.yes_weak]
    change (1 : ℝ) ≤ (if f then 1 else 0) ↔ f = true
    cases f <;> simp
  rw [emitRule, Rule.eval, Tree.eval]
  split
  · rename_i h
    cases he.mp h
    rfl
  · rename_i h
    cases f
    · rfl
    · exact (h (he.mpr rfl)).elim

theorem emitCode_spec {X H : Type} [Pack H] (a : X → H) (L : X → List Bool) :
    Build.Executes 1 (len L)
      (fun x s => ⟨((L x).length : ℝ) :: (words (a x) ++ s), [], rows (L x), []⟩)
      (fun x s => ⟨words (a x) ++ s, emit (L x), [], []⟩) emitCode := by
  let q := Part.line emitRule
  let W := 21 + Part.countGate.size + q.size + width H
  refine ⟨W, fun x s => ?_⟩
  let stack (l : List Bool) (r : List ℝ) : Stacks := ⟨words (a x) ++ s, r, rows l, []⟩
  have run (l : List Bool) (r : List ℝ) :
      q.times.Runs (Part.counted l.length (stack l r))
        ⟨words (a x) ++ s, emit l ++ r, [], []⟩
        (W * (l.length + 1)) (W * (l.length + 1) + s.length + r.length) := by
    induction l generalizing r with
    | nil =>
      refine (Part.zero_times q (stack [] r)).mono ?_ ?_
      · simp only [List.length_nil, Nat.zero_add, Nat.mul_one, W]
        omega
      · simp only [stack, Quad.size, List.length_append, words_length, rows_length,
          List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.mul_one, W]
        omega
    | cons f l ih =>
      let out := if f then [(l.length : ℝ)] else []
      have body : q.Runs (Part.counted l.length (stack (f :: l) r))
          (Part.counted l.length (stack l (out ++ r)))
          q.size (20 + (Part.counted l.length (stack (f :: l) r)).size + q.size) :=
        Part.line_run emitRule (ports (l.length : ℝ) () f ()) _ (stack l r)
          ⟨rfl, rfl, rfl, rfl⟩ (emitRule_eval _ f)
      simp only [emit, List.length_cons, List.append_assoc]
      refine (Part.succ_times l.length body (ih (out ++ r))).mono ?_ ?_
      · rw [Nat.mul_succ W (l.length + 1)]
        unfold W
        omega
      · have unread : l.length + 1 ≤ W * (l.length + 1) :=
          Nat.le_mul_of_pos_left _ (by unfold W; omega)
        have hpush : out.length ≤ 1 := by cases f <;> simp [out]
        rw [Nat.mul_succ W (l.length + 1), Part.counted_size]
        simp only [stack, Quad.size, List.length_append, words_length, rows_length,
          width_bool, Nat.one_mul, List.length_cons, List.length_nil, max_le_iff]
        unfold W at unread ⊢
        omega
  simpa only [emitCode, q, len, pow_one, List.append_nil, List.length_nil, Nat.add_zero,
    Part.counted, stack]
    using run (L x) []

theorem emit_run {X H : Type} [Pack H] (a : X → H) (L : X → List Bool) :
    Flow 1 (len L)
      (fun x s => ⟨((L x).length : ℝ) :: (words (a x) ++ s), [], rows (L x), []⟩)
      (fun x s => ⟨words (a x) ++ s, emit (L x), [], []⟩) :=
  (emitCode_spec a L).flow

end
end Lumii.Driver
