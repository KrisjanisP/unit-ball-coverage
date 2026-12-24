import Lumii.PlaneCut.Ram.Generator.RawCode
import Lumii.PlaneCut.Ram.Generator.Table
import Lumii.PlaneCut.Ram.Compress

/-!
Compile the initializer and the halving segment from two direct recipes.
-/

namespace Lumii.PlaneCut.Ram.Generator

/-- Generate and normalize the raw rows, with a bound on the table charge. -/
def initCode (a b : Trace.Recipe .direct Key) : Part × ℕ :=
  let x := rawCode a
  let y := rawCode b
  (tables (x.1.seq y.1), multiplier (x.2+y.2+4))

/-- Follow the initializer with the prepared halving segment. -/
def halveCode (a b : Trace.Recipe .direct Key) : Part × ℕ :=
  let z := initCode a b
  (Halve.part z.1, Halve.factor z.2)

theorem initCode_spec :
    let z := initCode Trace.cellMasks.recipe Trace.pairMasks.recipe
    Halve.BuildsRows z.1 z.2 :=
  builds ((rawCode_spec _).append (rawCode_spec _))

theorem halveCode_spec :
    let z := halveCode Trace.cellMasks.recipe Trace.pairMasks.recipe
    Compress.Halves Trace.engine z.1 z.2 :=
  Halve.BuildsRows.halves initCode_spec

end Lumii.PlaneCut.Ram.Generator
