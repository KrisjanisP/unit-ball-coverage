import Lumii.PlaneCut.Trace.Graphs

/-! The two explicit pair contacts, tested in the open parent. -/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut.Trace
noncomputable section
open scoped Classical

def pairMasks : Patterns (fun (k : Key) (q : Trapezoid × Key) =>
    finiteMeet q.1.band.region q.2 k) := by
  let A : Located (fun (_ : Key) (q : Trapezoid × Key) => q.2.1) :=
    Located.param (fun q : Trapezoid × Key => q.2.1)
  let B : Located (fun (k : Key) (_ : Trapezoid × Key) => k.1) := Located.centre
  let d := B.sub A
  let z := d.normSq
  let r := Value.param (K := Key) (fun q : Trapezoid × Key => q.2.2)
  let s : Value (fun (k : Key) (_ : Trapezoid × Key) => k.2) := Value.slot .radius
  let t := (r.sub s |>.add z).div ((Value.slot (.lit .two)).mul z)
  let D := (r.div z).sub t.sq
  let c := A.add (d.scale t)
  let offset := d.turn.scale D.sqrt
  let hits : Hits (fun (k : Key) (q : Trapezoid × Key) => pairPoints q.2 k) := by
    let raw := Hits.guard (A.eq B) (Hits.guard (D.lt (Value.slot (.lit .zero)))
      (Hits.pair (c.add offset) (c.sub offset)))
    intro P h
    exact (raw P h).copy (by
      intro k q
      by_cases hc : q.2.1 = k.1 <;>
        by_cases hd : q.2.2 / ‖k.1 - q.2.1‖ ^ 2 -
          ((q.2.2 - k.2 + ‖k.1 - q.2.1‖ ^ 2) / (2 * ‖k.1 - q.2.1‖ ^ 2)) ^ 2 < 0 <;>
        simp [pairPoints, Calc.val, Literal.val, hc, hd])
  let distinct := ((A.eq B).both (r.eq s)).copy (by
    intro k q
    exact Prod.ext_iff.symm)
  exact (distinct.neg.both (hits _ (fun _ V => inRegion (fun q => q.1) V))).copy (by
    intro k q
    rfl)

end
end Lumii.PlaneCut.Trace
