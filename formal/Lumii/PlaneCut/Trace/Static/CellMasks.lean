import Lumii.PlaneCut.Trace.CellMasks
import Lumii.PlaneCut.Trace.Static.Graphs

/-! Static candidate pools for the eleven-site cell test. Both strict
distance tests use the same closed-band filter. -/

namespace Lumii.PlaneCut.Trace.Static

variable {Q : Type}

def radial : Pool Key :=
  let C := Point.param (K := Key)
  let D := Point.centre.sub C
  let V := D.scale (Term.param.div D.normSq).sqrt
  Pool.pair (C.add V) (C.sub V)

theorem rep_radial (s : Q → Key) : radial.Rep (Trace.radialHits s) := by
  have hC := Point.rep_param (K := Key) fun q => (s q).1
  have hD := Point.rep_centre.sub hC
  have hV := hD.scale (Term.Rep.sqrt (Term.Rep.div (Term.rep_param (fun q => (s q).2)) hD.normSq))
  exact Pool.rep_pair (hC.add hV) (hC.sub hV)

def side : Pool Key :=
  let Z := Point.centre
  let C := Point.param (K := Key)
  let F := Code.wild (K := Key)
  let Y := Point.xy (Z.coord 0) (C.coord 1)
  let R := Pool.guard (Z.eq C) radial
  fun f => (F.both (f Y)).either (F.neg.both (R f))

theorem rep_side (s : Q → Side) : side.Rep (Trace.sideHits s) := by
  have hZ := Point.rep_centre (Q := Q)
  have hC := Point.rep_param (K := Key) fun q => (support (s q)).1
  have hY := Point.rep_xy (hZ 0) (hC 1)
  have hR := (rep_radial (fun q => support (s q))).guard (hZ.eq hC)
  intro P h f hf
  unfold Trace.sideHits
  apply Represents.copy
  exact ((rep_param _).both (hf hY)).either ((rep_param _).neg.both (hR P h f hf))

def ends : Pool Key :=
  let X := Term.param (K := Key)
  let Y := Term.slot (K := Key) (.coord 1)
  Pool.insert (Point.xy X (height X)) (Pool.pair (Point.xy X (height X)) (Point.xy X Y))

theorem rep_ends (x : Trapezoid → ℝ) : ends.Rep (Trace.endHits x) := by
  have hX : Term.Rep (K := Key) Term.param (Value.param x) := Term.rep_param x
  exact Pool.rep_insert (Point.rep_xy hX (rep_lower id hX))
    (Pool.rep_pair (Point.rep_xy hX (rep_upper id hX))
      (Point.rep_xy hX (Term.rep_slot (.coord 1))))

def raw : Pool Key :=
  Pool.insert Point.centre ((ends.union ends).union (side.union side))

theorem rep_raw : raw.Rep Trace.rawHits := by
  have hEnds := (rep_ends (fun c => c.band.lo)).union (rep_ends (fun c => c.band.hi))
  have hSides := (rep_side Trapezoid.bottom).union (rep_side Trapezoid.top)
  exact Pool.rep_insert Point.rep_centre (hEnds.union hSides)

def tests : Pool Key := raw.filter inClosed

theorem rep_tests : tests.Rep Trace.testHits := by
  have hf := rep_raw.filter (g := inClosed) (R := fun _ c x => x ∈ c.band.closed)
    (D := fun _ V => Trace.inClosed id V) (fun hp => rep_inClosed id hp)
  exact hf

set_option compiler.extract_closed false in
@[noinline] def cell (_ : Unit) : Code Key :=
  let Z := Point.centre
  let R := Term.slot (K := Key) .radius
  let inside := tests fun p => (p.sub Z).normSq.lt R
  let outside := tests fun p => R.lt (p.sub Z).normSq
  inside.both outside

theorem cell_spec : Represents (cell ()) Trace.cellMasks := by
  have hZ := Point.rep_centre (Q := Trapezoid)
  have hR : Term.Rep (K := Key) (Q := Trapezoid) _ _ := Term.rep_slot .radius
  unfold cell Trace.cellMasks
  exact (rep_tests _ _ _ (fun hp => Term.Rep.lt (hp.sub hZ).normSq hR)).both
    (rep_tests _ _ _ (fun hp => Term.Rep.lt hR (hp.sub hZ).normSq))

end Lumii.PlaneCut.Trace.Static
