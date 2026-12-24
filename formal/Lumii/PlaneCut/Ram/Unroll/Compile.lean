import Lumii.PlaneCut.Ram.Unroll.Plot
import Lumii.PlaneCut.Ram.Unroll.Dispatch

/-! Assemble the bounded plotter part and its run budget. -/

namespace Lumii.PlaneCut.Ram.Unroll
open Rewrite

/-- Compile plotter code for every local input length through `N`. -/
def compile (a b : Trace.Recipe .direct Key) (ρ j N : ℕ) : Part × ℕ :=
  dispatchCode (fun m => segment m (plot a b ρ j m)) N

theorem compile_runs (ρ j N : ℕ) :
    ∀ (u : Local.Request), u.X.length ≤ N → ∀ S : List ℝ,
      (compile Trace.cellMasks.recipe Trace.pairMasks.recipe ρ j N).1.Runs
        ((u.start ρ).join ⟨[],[],[],S⟩) ((u.done ρ j).join ⟨[],[],[],S⟩)
        (compile Trace.cellMasks.recipe Trace.pairMasks.recipe ρ j N).2
        ((compile Trace.cellMasks.recipe Trace.pairMasks.recipe ρ j N).2+S.length) :=
  dispatchCode_runs _ ρ j N fun m _ => segment_runs m ρ j _ (plot_correct ρ j m)

theorem compile_plots :
    let z := compile Trace.cellMasks.recipe Trace.pairMasks.recipe
      Stopped.program.param.ρ Stopped.program.param.j (2^Dfs.rootExponent Stopped.program)
    Dfs.Plots Stopped.program z.1 z.2 := by
  dsimp only
  intro X _ hx _ k n c d b r S
  have hr := compile_runs Stopped.program.param.ρ Stopped.program.param.j
    (2^Dfs.rootExponent Stopped.program) ⟨X,k,n,c,d,b,r⟩ hx S
  simp only [Local.Request.start,Local.Request.done,Quad.join,List.append_nil,List.nil_append] at hr
  exact hr

end Lumii.PlaneCut.Ram.Unroll
