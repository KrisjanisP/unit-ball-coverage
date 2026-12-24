import Lumii.Driver.Flat

/-! Bounded traces of the finite ROM, with arbitrary scratch registers and address. -/

namespace MaxCover.FlatSpec
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive

noncomputable section

variable {b : ℕ}

theorem empty_program (file : Store b) :
    let r := Flat.flatten []
    let x : Flat.State r.size b := ⟨r.start, file⟩
    r.size = 1 ∧ r.start = r.stop ∧ Flat.Step r x x := by
  intro r x
  have hi : r.code[x.pc] = .stop :=
    Flat.code_locate (entry_mem [] 0 file)
  exact ⟨rfl, rfl, by rw [Flat.Step, hi]⟩

private def duplicateProgram : Program := [.jump 2, .jump 2, .jump 17]

/-- The first jump skips the duplicate entry; the third block jumps out
of range. Neither pre-jump PC is the stop PC. -/
theorem duplicate_jumps (file : Store b) (fits : ∀ a, file.top a ≤ b) :
    let p := duplicateProgram
    let r := Flat.flatten p
    let first : Flat.State r.size b := ⟨r.start, file⟩
    let third := Flat.project p (entry p 2 file)
    let halt : Flat.State r.size b := ⟨r.stop, file⟩
    first.pc.val = 1 ∧ third.pc.val = 3 ∧
      r.code[first.pc] = .jump third.pc ∧
      r.code[(⟨2, by decide⟩ : Fin r.size)] = .jump third.pc ∧
      r.code[third.pc] = .jump halt.pc ∧ r.code[halt.pc] = .stop ∧
      first.pc ≠ r.stop ∧ third.pc ≠ r.stop ∧
      Flat.Step r first third ∧ Flat.Step r third halt := by
  intro p r first third halt
  have hfirst : r.code[first.pc] = .jump third.pc :=
    Flat.code_locate (entry_mem p 0 file)
  have hdup : r.code[(⟨2, by decide⟩ : Fin r.size)] = .jump third.pc := by
    rw [Flat.code_eq]
    rfl
  have hthird : r.code[third.pc] = .jump halt.pc :=
    Flat.code_locate (entry_mem p 2 file)
  have hhalt : r.code[halt.pc] = .stop :=
    Flat.code_locate (List.mem_cons_self : none ∈ controls p)
  have hidxFirst : first.pc.val = 1 := by
    simp [first, r, p, duplicateProgram, Flat.flatten, Flat.locate, controls, Block.nodes,
      List.idxOf_cons_ne]
  have hidxThird : third.pc.val = 3 := by
    simp [third, p, duplicateProgram, Flat.project, entry, Flat.locate, controls, Block.nodes,
      List.idxOf_cons_ne]
  refine ⟨hidxFirst, hidxThird, hfirst, hdup, hthird, hhalt, ?_, ?_, ?_, ?_⟩
  · intro h
    have hs := (Flat.stop_iff p first.pc).mpr h
    rw [hfirst] at hs
    cases hs
  · intro h
    have hs := (Flat.stop_iff p third.pc).mpr h
    rw [hthird] at hs
    cases hs
  · have ht : tick p (entry p 0 file) = entry p 2 file := rfl
    have hs : Primitive.Safe (entry p 0 file) := ⟨fits, trivial⟩
    simpa only [ht] using! Flat.project_step (entry_mem p 0 file) hs
  · have ht : tick p (entry p 2 file) = (⟨none, file⟩ : Config b) := rfl
    have hs : Primitive.Safe (entry p 2 file) := ⟨fits, trivial⟩
    simpa only [ht] using! Flat.project_step (entry_mem p 2 file) hs

private def guardedProgram : Program :=
  [.branch .zero (.exec .zero (.jump 1)) (.exec .div (.jump 1))]

/-- Both branches select an exec node, write only scratch slot 0, and
execute the jump to the stop PC. -/
theorem guarded_division (file : Store b) (fits : ∀ a, file.top a ≤ b) :
    let p := guardedProgram
    let r := Flat.flatten p
    let op : Atom := if file.tmp 0 = 0 then .zero else .div
    let value : ℝ := if file.tmp 0 = 0 then 0 else file.tmp 1 / file.tmp 0
    let written := {file with tmp := Function.update file.tmp 0 value}
    let first : Flat.State r.size b := ⟨r.start, file⟩
    let exec := Flat.project p ⟨some (.exec op (.jump 1)), file⟩
    let jump := Flat.project p ⟨some (.jump 1), written⟩
    let halt : Flat.State r.size b := ⟨r.stop, written⟩
    r.code[exec.pc] = .exec op jump.pc ∧ r.code[jump.pc] = .jump halt.pc ∧
      Flat.Step r first exec ∧ Flat.Step r exec jump ∧ Flat.Step r jump halt ∧
      halt.file.tmp 0 = value := by
  intro p r op value written first exec jump halt
  have hmExec : some (.exec op (.jump 1)) ∈ controls p := by
    by_cases h : file.tmp 0 = 0 <;> simp [op, h, p, guardedProgram, controls, Block.nodes]
  have hmJump : some (.jump 1) ∈ controls p := by
    simp [p, guardedProgram, controls, Block.nodes]
  refine ⟨Flat.code_locate hmExec, Flat.code_locate hmJump, ?_, ?_, ?_,
    Function.update_self (0 : Fin 4) value file.tmp⟩
  · have ht : tick p (entry p 0 file) = (⟨some (.exec op (.jump 1)), file⟩ : Config b) := by
      by_cases h : file.tmp 0 = 0 <;>
        simp [p, guardedProgram, entry, tick, Test.check, op, h]
    have hs : Primitive.Safe (entry p 0 file) := ⟨fits, trivial⟩
    simpa only [ht] using! Flat.project_step (entry_mem p 0 file) hs
  · let x : Config b := ⟨some (.exec op (.jump 1)), file⟩
    have hv : op.Valid file := by
      by_cases h : file.tmp 0 = 0 <;> simp [op, h, Atom.Valid]
    have hw : op.perform file hv = written := by
      have asOp (a : Atom) (ha : op = a) (va : a.Valid file) :
          op.perform file hv = a.perform file va := by subst a; rfl
      by_cases h : file.tmp 0 = 0
      · rw [asOp .zero (by simp [op, h]) trivial]
        simp [Atom.perform, written, value, h]
      · rw [asOp .div (by simp [op, h]) h]
        simp [Atom.perform, written, value, h]
    have ht : tick p x = (⟨some (.jump 1), written⟩ : Config b) := by
      simp only [x, tick, dite_eq_left hv, hw]
    have hs : Primitive.Safe x := ⟨fits, hv⟩
    simpa only [ht] using! Flat.project_step hmExec hs
  · let x : Config b := ⟨some (.jump 1), written⟩
    have ht : tick p x = (⟨none, written⟩ : Config b) := rfl
    have hs : Primitive.Safe x := ⟨fits, trivial⟩
    simpa only [ht] using! Flat.project_step hmJump hs

/-- A zero denominator admits no outgoing step from the div node itself. -/
theorem zero_div_stuck (file : Store b) (h : file.tmp 0 = 0)
    (y : Flat.State (Flat.flatten guardedProgram).size b) :
    ¬ Flat.Step (Flat.flatten guardedProgram)
      (Flat.project guardedProgram ⟨some (.exec .div (.jump 1)), file⟩) y := by
  have hm : some (.exec .div (.jump 1)) ∈ controls guardedProgram := by
    simp [guardedProgram, controls, Block.nodes]
  intro hs
  exact (hs.valid (Flat.code_locate hm)) h

end
end MaxCover.FlatSpec
