import Lumii.PlaneCut.Trace.Point
import Lumii.PlaneCut.Trace.Root
import Lumii.PlaneCut.Trace.Quotient
import Lumii.PlaneCut.Run

/-!
Use the actual branch predicates. A flat side is encoded by a zero
multiplier of the root. Both the strict and weak tests use the same
height expressions, including a zero radicand at a vertical tangent.
-/

open Lumii.SphereChart

namespace Lumii.PlaneCut.Trace
noncomputable section
open scoped Classical

def support : Side → Key
  | .flat y => (point 0 y, 0)
  | .arc s _ => s

def direction : Side → ℝ
  | .flat _ => 0
  | .arc _ u => if u then 1 else -1

theorem height_eq (s : Side) (x : ℝ) :
    (support s).1 1 + direction s * Real.sqrt ((support s).2 - (x - (support s).1 0)^2) =
      s.height x := by
  cases s with
  | flat y => simp [support, point, direction, Side.height]
  | arc _ _ => rfl

variable {K Q : Type} [Channels K] {v : Position K Q} {a : Scalar K Q}

def height (s : Q → Side) (X : Value a) : Value (fun k q => (s q).height (a k q)) :=
  let x := Value.param (K := K) fun q => (support (s q)).1 0
  let y := Value.param (K := K) fun q => (support (s q)).1 1
  let r := Value.param (K := K) fun q => (support (s q)).2
  let u := Value.param (K := K) fun q => direction (s q)
  (y.add (u.mul (r.sub (X.sub x).sq).sqrt)).copy fun _ _ => height_eq _ _

def lower (c : Q → Trapezoid) (X : Value a) :
    Value (fun k q => (c q).band.lower (a k q)) :=
  (height (fun q => (c q).bottom) X).copy fun _ q => by rw [(c q).lower]

def upper (c : Q → Trapezoid) (X : Value a) :
    Value (fun k q => (c q).band.upper (a k q)) :=
  (height (fun q => (c q).top) X).copy fun _ q => by rw [(c q).upper]

def inRegion (c : Q → Trapezoid) (V : Located v) :
    Patterns (fun k q => v k q ∈ (c q).band.region) :=
  let X := V.coord 0
  let Y := V.coord 1
  let l := Value.param (K := K) fun q => (c q).band.lo
  let r := Value.param (K := K) fun q => (c q).band.hi
  (l.lt X).both ((X.lt r).both (((lower c X).lt Y).both (Y.lt (upper c X))))

def inClosed (c : Q → Trapezoid) (V : Located v) :
    Patterns (fun k q => v k q ∈ (c q).band.closed) :=
  let X := V.coord 0
  let Y := V.coord 1
  let l := Value.param (K := K) fun q => (c q).band.lo
  let r := Value.param (K := K) fun q => (c q).band.hi
  (l.le X).both ((X.le r).both (((lower c X).le Y).both (Y.le (upper c X))))

end
end Lumii.PlaneCut.Trace
