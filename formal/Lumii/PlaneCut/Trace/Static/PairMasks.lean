import Lumii.PlaneCut.Trace.PairMasks
import Lumii.PlaneCut.Trace.Static.Graphs

/-! Static masks for the two pair contacts in the open parent. The guard
excludes negative discriminants, retaining zero for tangency. -/

namespace Lumii.PlaneCut.Trace.Static

set_option compiler.extract_closed false in
@[noinline] def pair (_ : Unit) : Code Key :=
  let A := Point.param (K := Key)
  let B := Point.centre
  let d := B.sub A
  let z := d.normSq
  let r := Term.param (K := Key)
  let s := Term.slot (K := Key) .radius
  let t := (r.sub s |>.add z).div ((Term.slot (.lit .two)).mul z)
  let D := (r.div z).sub t.sq
  let c := A.add (d.scale t)
  let offset := d.turn.scale D.sqrt
  let hits := Pool.guard (A.eq B) (Pool.guard (D.lt (Term.slot (.lit .zero)))
    (Pool.pair (c.add offset) (c.sub offset)))
  let distinct := (A.eq B).both (r.eq s)
  distinct.neg.both (hits inRegion)

theorem pair_spec : Represents (pair ()) Trace.pairMasks := by
  have hA := Point.rep_param (K := Key) (fun q : Trapezoid × Key => q.2.1)
  have hB := Point.rep_centre (Q := Trapezoid × Key)
  have hd := hB.sub hA
  have hz : Term.Rep _ _ := hd.normSq
  have hr : Term.Rep (K := Key) _ _ := Term.rep_param (fun q : Trapezoid × Key => q.2.2)
  have hs : Term.Rep (K := Key) (Q := Trapezoid × Key) _ _ := Term.rep_slot .radius
  have ht : Term.Rep _ _ := Term.Rep.div (Term.Rep.add (hr.sub hs) hz)
    (Term.Rep.mul (Term.rep_slot (.lit .two)) hz)
  have hD : Term.Rep _ _ := Term.Rep.sub (hr.div hz) ht.sq
  have hc := hA.add (hd.scale ht)
  have hoffset := hd.turn.scale hD.sqrt
  have hPoints := Pool.rep_pair (hc.add hoffset) (hc.sub hoffset)
  have hHits := (hPoints.guard (hD.lt (Term.rep_slot (.lit .zero)))).guard (hA.eq hB)
  have hRegion := hHits (fun _ q x => x ∈ q.1.band.region)
    (fun _ V => Trace.inRegion Prod.fst V) inRegion (fun hp => rep_inRegion Prod.fst hp)
  unfold pair Trace.pairMasks
  apply Represents.copy
  apply Represents.both
  · apply Represents.neg
    apply Represents.copy
    exact (hA.eq hB).both (hr.eq hs)
  · apply Represents.copy
    exact hRegion

end Lumii.PlaneCut.Trace.Static
