import Lumii.Driver.ArrayStep

/-! Read addresses, writes, underflow and control flow on a concrete array. -/

namespace MaxCover.ArraySpec
open Lumii.Driver.Addressed Lumii.PlaneCut.Ram.Scan

noncomputable section

private def words : ℕ → ℝ
  | 0 => 2
  | 4 => 5
  | 8 => 7
  | 12 => 11
  | _ => 97

private def start (operands last : ℕ) : State :=
  ⟨1, fun _ => 0, ⟨(fun | none => operands | some i => if i = 2 then last else 0), words⟩⟩

private def rom (op : Ins) : Machine := ⟨[.jump 0, op]⟩

/-- In top-first order `le` receives `b, a, y, x` = `11, 7, 5, 2`.
It selects `a`, overwrites the bottom operand, and leaves one live word. -/
theorem scalar_le_four :
    let u := execute (rom (.scalar .le)) (start 4 0)
    u.reads = [12, 8, 4, 0] ∧ u.store = some (0, 7) ∧ u.next.pc = 2 ∧
      u.next.bank.top none = 1 ∧ u.next.bank.mem 0 = 7 := by
  let x := start 4 0
  let op : Ins := .scalar .le
  have h : evaluate op x.pc x.reg
      ((x.bank.addresses (src op) (count op (x.bank.top (src op)))).map x.bank.mem) =
      ⟨2, x.reg, some (none, 7)⟩ := by
    change (⟨2, x.reg, some (none, if (2 : ℝ) ≤ 5 then 7 else 11)⟩ : Change) = _
    rw [ite_eq_left (by norm_num : (2 : ℝ) ≤ 5)]
  change let u := act op x
         u.reads = [12, 8, 4, 0] ∧ u.store = some (0, 7) ∧ u.next.pc = 2 ∧
           u.next.bank.top none = 1 ∧ u.next.bank.mem 0 = 7
  dsimp only [act]
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Three operands are insufficient: there is no read, no write, and
the entire next state, including the PC, equals the input state. -/
theorem scalar_le_three_stalls :
    execute (rom (.scalar .le)) (start 3 2) = ⟨start 3 2, [], none⟩ := by
  change (⟨⟨1, (start 3 2).reg, (start 3 2).bank.pop none 0⟩, [], none⟩ :
    Transition) = _
  rw [Bank.pop, Nat.sub_zero, Function.update_eq_self]
  rfl

/-- Empty tape 2 jumps to the target, preserving all registers and memory,
even though the operand stack is not empty. -/
theorem pop_last_empty_jumps :
    execute (rom (.pop 2 9)) (start 3 0) = ⟨{start 3 0 with pc := 9}, [], none⟩ := by
  change (⟨⟨9, (start 3 0).reg, (start 3 0).bank.pop (some 2) 0⟩, [], none⟩ :
    Transition) = _
  rw [Bank.pop, Nat.sub_zero, Function.update_eq_self]

/-- Push moves the operand at address 8 to tape 2, whose depth-two slot
is at address 11, and advances the PC. -/
theorem push_last_nonzero_depth :
    let u := execute (rom (.push 2)) (start 3 2)
    u.reads = [8] ∧ u.store = some (11, 7) ∧ u.next.pc = 2 ∧
      u.next.bank.top none = 2 ∧ u.next.bank.top (some 2) = 3 ∧
      u.next.bank.mem 11 = 7 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end
end MaxCover.ArraySpec
