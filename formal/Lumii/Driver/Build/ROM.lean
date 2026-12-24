import Lumii.Driver.Build.Programs
import Lumii.Driver.FlatRun
import Lumii.Driver.Threshold

/-! Generate finite vectors of primitive instructions from the dimension alone. -/

open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
open Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver.Build

def signedROM (d : ℕ) : Flat.ROM := Flat.flatten (Primitive.compile (signedProgram d))

def weightedROM (d : ℕ) : Flat.ROM := Flat.flatten (Primitive.compile (weightedProgram d))

def unitROM (d : ℕ) : Flat.ROM := Flat.flatten (Primitive.compile (unitProgram d))

/-- Choose the common width before compiling: the flat store type depends on it. -/
theorem compiled_le {M : Machine} {u v : Stacks} {t b c C : ℕ}
    (h : RunsOn M u v (c * t) (c * b)) (hc : c ≤ C) :
    Flat.Runs (Flat.flatten (Primitive.compile M)) u v (23 * (C * t)) (C * b) :=
  Flat.compiled (h.mono (Nat.mul_le_mul_right _ hc) (Nat.mul_le_mul_right _ hc))

end Lumii.Driver.Build
