import Lumii.PlaneCut.Ram.Pad
import Lumii.PlaneCut.Ram.Radius.Pass

/-!
Group by centre and squared radius by sorting once and folding adjacent
ties. The sixth slot gives the tape sorter its fixed record width.
The accumulator holds the most recent group first.
-/

namespace Lumii.PlaneCut.Ram.Fast
noncomputable section
open Input

def pack (r : Row) : Fin 6 → ℝ :=
  ![r.key.1 0,r.key.1 1,r.key.2,r.inside,r.outside,0]

def rowLE (r s : Row) := TapeSort.keyLE r.key s.key

def ordered (L : List Row) := (L.map Radius.square).mergeSort rowLE

def push : List Row → Row → List Row
  | [], r => [r]
  | s::B, r => if r.key = s.key then s.accumulate r :: B else r :: s :: B

def collapse (X : List Row) := (X.foldl push []).reverse

end
end Lumii.PlaneCut.Ram.Fast
