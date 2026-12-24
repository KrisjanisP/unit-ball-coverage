import Lumii.Driver.PrimitiveStore
import Lumii.Driver.PrimitiveCode

/-! Finite runs of emitted blocks with arbitrary initial scratch registers.
`Span` checks each executed node for safety, including the arithmetic guards. -/

namespace MaxCover.PrimitiveSpec
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
open Lumii.PlaneCut.Ram.Scan

noncomputable section

private def start (depth last : ℕ) (u v : ℝ) : State :=
  ⟨0, fun _ => 0, ⟨(fun | none => depth | some i => if i = 2 then last else 0),
    (fun | 0 => u | 4 => v | 8 => 7 | 12 => 11 | _ => 97)⟩⟩

private def boot (op : Ins) (x : State) (tmp : Fin 4 → ℝ) (addr : ℕ) : Config 4 :=
  entry [emit 0 op] 0 (cut 4 (input x tmp addr))

variable (tmp : Fin 4 → ℝ) (addr : ℕ)

private theorem completes (op : Ins) (x : State) (hp : x.pc = 0)
    (hx : x.Fits 4) (hy : (act op x).next.Fits 4) (hj : (act op x).next.pc = 1) :
    ∃ k ≤ (emit 0 op).height, ∃ t d, Span [emit 0 op] (boot op x tmp addr)
      ⟨none, cut 4 (input (act op x).next t d)⟩ k := by
  obtain ⟨hs, t, d, he⟩ := emit_correct op x tmp addr hx hy
  rw [hp] at hs he
  obtain ⟨k, hk, h⟩ := block_span [emit 0 op] (emit 0 op) _ hs
  rw [he, hj] at h
  exact ⟨k, hk, t, d, h⟩

theorem scalar_le_height : (emit 0 (.scalar .le)).height = 23 := rfl

/-- The successful arity check leads to four successive pop-reads into
slots 0 through 3, before the comparison or any write. -/
theorem scalar_le_fetch :
    (emit 0 (.scalar .le)) = .branch (.short none 4) (.jump 0)
      (readWord none 0 (readWord none 1 (readWord none 2 (readWord none 3
        (finishOp 0 (.scalar .le)))))) := rfl

/-- At the comparison node a tie selects the write from scratch slot 1,
not the alternative in slot 0. -/
theorem scalar_le_tie_branch (x : Store 4) (h : x.tmp 3 = x.tmp 2) :
    tick [emit 0 (.scalar .le)] ⟨some (finishOp 0 (.scalar .le)), x⟩ =
      ⟨some (pushWord none 1 1), x⟩ := by
  simp [tick, finishOp, Test.check, h]

/-- The four operands, top first, are 11, 7, 5, 5. The comparison
consumes all four and replaces the bottom 5 by 7. -/
theorem scalar_le_tie :
    ∃ k ≤ 23, ∃ y : Store 4,
      Span [emit 0 (.scalar .le)] (boot (.scalar .le) (start 4 0 5 5) tmp addr) ⟨none, y⟩ k ∧
      y.top none = 1 ∧ y.mem 0 = 7 := by
  obtain ⟨k, hk, t, d, h⟩ := completes tmp addr (.scalar .le) (start 4 0 5 5) rfl
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide) rfl
  rw [scalar_le_height] at hk
  refine ⟨k, hk, _, h, rfl, ?_⟩
  change (if (5 : ℝ) ≤ 5 then 7 else 11) = (7 : ℝ)
  norm_num

theorem div_by_zero :
    ∃ k ≤ 16, ∃ y : Store 4,
      Span [emit 0 (.scalar .div)] (boot (.scalar .div) (start 2 0 5 0) tmp addr) ⟨none, y⟩ k ∧
      y.top none = 1 ∧ y.mem 0 = 0 := by
  obtain ⟨k, hk, t, d, h⟩ := completes tmp addr (.scalar .div) (start 2 0 5 0) rfl
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide) rfl
  refine ⟨k, hk, _, h, rfl, ?_⟩
  change (if (0 : ℝ) = 0 then 0 else 5 / 0) = (0 : ℝ)
  norm_num

theorem negative_root :
    ∃ k ≤ 12, ∃ y : Store 4,
      Span [emit 0 (.scalar .root)] (boot (.scalar .root) (start 1 0 (-5) 0) tmp addr)
        ⟨none, y⟩ k ∧ y.top none = 1 ∧ y.mem 0 = 0 := by
  obtain ⟨k, hk, t, d, h⟩ := completes tmp addr (.scalar .root) (start 1 0 (-5) 0) rfl
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide) rfl
  refine ⟨k, hk, _, h, rfl, ?_⟩
  change (if (-5 : ℝ) < 0 then 0 else Real.sqrt (-5)) = (0 : ℝ)
  norm_num

/-- The short branch and jump return to the same block with the entire
finite store unchanged, including scratch. -/
theorem add_underflow :
    let x := boot (.scalar .add) (start 1 2 5 0) tmp addr
    Span [emit 0 (.scalar .add)] x x 2 := by
  let x := boot (.scalar .add) (start 1 2 5 0) tmp addr
  have fits : (start 1 2 5 0).Fits 4 := by intro a; fin_cases a <;> decide
  exact (Span.single (p := [emit 0 (.scalar .add)]) (x := x)
    (y := ⟨some (.jump 0), x.file⟩) ⟨fits, trivial⟩ rfl).join
    (Span.single ⟨fits, trivial⟩ rfl)

/-- The operand stack is nonempty but tape 2 is empty. The target at
index 2 is distinct from both the pop and its fall-through. -/
theorem pop_empty :
    let p : Program := [emit 0 (.pop 2 2), .jump 0, .jump 1]
    let x := cut 4 (input (start 3 0 5 0) tmp addr)
    Span p (entry p 0 x) ⟨some (.jump 1), x⟩ 2 := by
  let p : Program := [emit 0 (.pop 2 2), .jump 0, .jump 1]
  let x := cut 4 (input (start 3 0 5 0) tmp addr)
  have fits : (start 3 0 5 0).Fits 4 := by intro a; fin_cases a <;> decide
  exact (Span.single (p := p) (x := entry p 0 x) (y := ⟨some (.jump 2), x⟩) ⟨fits, trivial⟩ rfl).join
    (Span.single ⟨fits, trivial⟩ rfl)

/-- Transfer the word at address 8 to tape 2, depth 2, at address 11. -/
theorem push_last :
    ∃ k ≤ 10, ∃ y : Store 4,
      Span [emit 0 (.push 2)] (boot (.push 2) (start 3 2 5 0) tmp addr) ⟨none, y⟩ k ∧
      y.top none = 2 ∧ y.top (some 2) = 3 ∧ y.mem 11 = 7 := by
  obtain ⟨k, hk, t, d, h⟩ := completes tmp addr (.push 2) (start 3 2 5 0) rfl
    (by intro a; fin_cases a <;> decide) (by intro a; fin_cases a <;> decide) rfl
  exact ⟨k, hk, _, h, rfl, rfl, rfl⟩

end
end MaxCover.PrimitiveSpec
