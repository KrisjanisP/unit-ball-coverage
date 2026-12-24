import Lumii.PlaneCut.Trace.Graphs

/-! Polynomial masks for the actual eleven-site open-conflict formula. -/

open Lumii.SphereChart

namespace Lumii.PlaneCut.Trace
noncomputable section
open scoped Classical

variable {Q : Type}

def radialHits (s : Q → Key) : Hits (fun (k : Key) q => radial (s q) k.1) :=
  let C := Located.param (K := Key) fun q => (s q).1
  let Z := Located.centre (Q := Q)
  let R := Value.param (K := Key) fun q => (s q).2
  let D := Z.sub C
  let V := D.scale (R.div D.normSq).sqrt
  Hits.pair (C.add V) (C.sub V)

private def flat : Side → Prop
  | .flat _ => True
  | .arc _ _ => False

def sideHits (s : Q → Side) : Hits (fun (k : Key) q => (s q).sites k.1) := by
  let Z := Located.centre (Q := Q)
  let C := Located.param (K := Key) fun q => (support (s q)).1
  let F := Patterns.param (K := Key) fun q => flat (s q)
  let Y := Located.xy (Z.coord 0) (C.coord 1)
  let R := Hits.guard (Z.eq C) (radialHits (fun q => support (s q)))
  intro P h
  refine ((F.both (h _ Y)).either (F.neg.both (R P h))).copy ?_
  intro k q
  cases hs : s q with
  | flat y => simp [hs, flat, support, point, Side.sites]
  | arc a u => simp [hs, flat, support, Side.sites]

def endHits (x : Trapezoid → ℝ) :
    Hits (fun (k : Key) c => Trapezoid.endSites c.band k.1 (x c)) :=
  let X := Value.param (K := Key) x
  let Y := Value.slot (Q := Trapezoid) (.coord 1)
  Hits.insert (Located.xy X (lower id X))
    (Hits.pair (Located.xy X (upper id X)) (Located.xy X Y))

def rawHits : Hits (fun (k : Key) (c : Trapezoid) => c.raw k.1) :=
  let L := endHits fun c => c.band.lo
  let R := endHits fun c => c.band.hi
  let B := sideHits Trapezoid.bottom
  let T := sideHits Trapezoid.top
  Hits.insert Located.centre ((L.union R).union (B.union T))

def testHits : Hits (fun (k : Key) (c : Trapezoid) => c.tests k.1) :=
  rawHits.filter (fun _ c x => x ∈ c.band.closed) (fun _ V => inClosed id V)

def cellMasks : Patterns (fun (k : Key) (c : Trapezoid) => c.reaches k) :=
  let Z := Located.centre (Q := Trapezoid)
  let R := Value.slot (Q := Trapezoid) .radius
  let inside := testHits (fun k _ x => ‖x - k.1‖^2 < k.2) (fun _ V => (V.sub Z).normSq.lt R)
  let outside := testHits (fun k _ x => k.2 < ‖x - k.1‖^2) (fun _ V => R.lt (V.sub Z).normSq)
  inside.both outside

end
end Lumii.PlaneCut.Trace
