import Lumii.PlaneCut.Ram.Unroll.Numbers
import Lumii.PlaneCut.Ram.Unroll.Compile
import Lumii.PlaneCut.Trace.Static.Core
import Lumii.PlaneCut.Ram.Generator.Compile

/-! Assemble the split segment and link it to the fixed DFS controller. -/

namespace Lumii.PlaneCut.Ram.Unroll

def parameters (a b : Trace.Static.Code Key) := tune (a.A+b.A) (max a.h b.h)

def plotter (a b : Trace.Static.Code Key) :=
  let t := parameters a b
  compile a.recipe b.recipe t.1 t.2.1 (2^t.2.2)

/-- Return the ratio, the segment after padding, and its cost factor. -/
def assemble (a b : Trace.Static.Code Key) : ℕ × Part × ℕ :=
  let t := parameters a b
  let p := Generator.halveCode a.recipe b.recipe
  let q := plotter a b
  (t.1, ((Compress.part t.2.2 p.1).seq q.1).seq Boundary.part,
    Compress.factor t.2.2 p.2+q.2+24+Boundary.factor)

def link (z : ℕ × Part × ℕ) :=
  Dfs.machine z.1 (Dfs.splitCode (Dfs.layout z.1) z.2.1)

variable {a b : Trace.Static.Code Key}
  (ha : Trace.Static.Represents a Trace.cellMasks) (hb : Trace.Static.Represents b Trace.pairMasks)
include ha hb

theorem parameters_spec :
    parameters a b = (Stopped.program.param.ρ, Stopped.program.param.j,
      Dfs.rootExponent Stopped.program) := by
  cases ha
  cases hb
  exact tune_spec Trace.catalogue

theorem plotter_spec :
    let q := plotter a b
    Dfs.Plots Stopped.program q.1 q.2 := by
  simp only [plotter,parameters_spec ha hb]
  cases ha
  cases hb
  exact compile_plots

theorem assemble_spec :
    let z := assemble a b
    z.1 = Stopped.program.param.ρ ∧ Dfs.AfterPad Stopped.program z.2.1 z.2.2 := by
  have hp : let p := Generator.halveCode a.recipe b.recipe
            Compress.Halves Trace.engine p.1 p.2 := by
    cases ha
    cases hb
    exact Generator.halveCode_spec
  simp only [assemble,parameters_spec ha hb,true_and]
  exact (plotter_spec ha hb).afterPad hp

theorem link_spec :
    let z := assemble a b
    let price := Dfs.frontFactor+z.2.2
    let M := link z
    let l := Dfs.layout Stopped.program.param.ρ
    let C := Dfs.allowance Stopped.program.param.ρ price
    Dfs.Wiring M l Stopped.program.param.ρ ∧ Dfs.HasLeaf M l Stopped.program C ∧
      Dfs.HasSplit M l Stopped.program C := by
  obtain ⟨hr,hp⟩ := assemble_spec ha hb
  simp only [link,hr]
  obtain ⟨g,hf,hl⟩ := Dfs.linked Stopped.program
    (Dfs.splitCode (Dfs.layout Stopped.program.param.ρ) (assemble a b).2.1)
    (Dfs.frontFactor+(assemble a b).2.2)
  exact ⟨g,hl,(hp.split hf).mono (le_max_right _ _)⟩

end Lumii.PlaneCut.Ram.Unroll
