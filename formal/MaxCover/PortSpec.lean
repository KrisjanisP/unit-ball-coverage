import Lumii.Driver.PortRun

/-! All four reads of a selection precede its in-place write. An empty
program already satisfies its exit condition on the initial packing. -/

namespace MaxCover.PortSpec
open Lumii.Driver Lumii.Driver.Addressed
open Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

noncomputable section

private def words : ℕ → ℝ
  | 0 => 2
  | 4 => 5
  | 8 => 7
  | 12 => 11
  | _ => 97

private def start : State :=
  ⟨0, fun _ => 0, ⟨(fun | none => 4 | some _ => 0), words⟩⟩

private def rom : Machine := ⟨[.scalar .le]⟩
private def atTick (n : ℕ) : Port 4 := (Port.tick rom)^[n] (Port.image 4 start [])

theorem scalar_le_reads :
    [0, 1, 2, 3].map (fun n => request rom (atTick n).ctl) =
        [.read 12, .read 8, .read 4, .read 0] ∧
      [0, 1, 2, 3, 4].map (fun n => (atTick n).ctl.pc) = [0, 0, 0, 0, 0] ∧
      (atTick 4).ctl.buf = [11, 7, 5, 2] := by
  exact ⟨rfl, rfl, rfl⟩

theorem scalar_le_commit_and_hold :
    let x := atTick 4
    let y := Port.tick rom x
    request rom x.ctl = .commit y.ctl (some (0, 7)) ∧ y.mem 0 = 7 ∧
      y.ctl.pc = 1 ∧ y.ctl.top none = 1 ∧ y.ctl.buf = [] ∧ Port.tick rom y = y := by
  let x := atTick 4
  have h : evaluate (.scalar .le) x.ctl.pc x.ctl.reg x.ctl.buf =
      ⟨1, x.ctl.reg, some (none, 7)⟩ := by
    change (⟨1, x.ctl.reg, some (none, if (2 : ℝ) ≤ 5 then 7 else 11)⟩ : Change) = _
    rw [ite_eq_left (by norm_num : (2 : ℝ) ≤ 5)]
  let top := Function.update (Function.update x.ctl.top none 0) none 1
  let c : Control := ⟨1, x.ctl.reg, top, []⟩
  have hr : request rom x.ctl = .commit c (some (0, 7)) := by
    change (let e := evaluate (.scalar .le) x.ctl.pc x.ctl.reg x.ctl.buf
            let t := Function.update x.ctl.top none 0
            match e.out with
            | none => Request.commit ⟨e.pc, e.reg, t, []⟩ none
            | some (l, v) => Request.commit ⟨e.pc, e.reg, Function.update t l (t l + 1), []⟩
                (some (cell l (t l), v))) = _
    rw [h]
    simp [c, top, cell, number]
  have ht : Port.tick rom x = ⟨c, Function.update x.mem 0 7⟩ := by
    rw [Port.tick, hr]
    rfl
  change request rom x.ctl = _ ∧ _
  rw [ht, hr]
  exact ⟨rfl, by simp, rfl, by simp [c, top], rfl, rfl⟩

private def emptyRom : Machine := ⟨[]⟩
private def emptyStacks : Stacks := ⟨[], [], [], []⟩

theorem empty_runsOn : RunsOn emptyRom emptyStacks emptyStacks 0 20 := by
  have fixed : emptyRom.step (emptyStacks.store 0 (fun _ => 0)) =
      emptyStacks.store 0 (fun _ => 0) := rfl
  refine ⟨⟨0, le_rfl, fun i _ => ⟨fun _ => 0, Function.iterate_fixed fixed i⟩⟩, fun i => ?_⟩
  rw [Function.iterate_fixed fixed i, Quad.width]
  exact le_rfl

theorem empty_port_runs : Port.Runs emptyRom emptyStacks emptyStacks 0 20 :=
  Port.single_access empty_runsOn

end
end MaxCover.PortSpec
