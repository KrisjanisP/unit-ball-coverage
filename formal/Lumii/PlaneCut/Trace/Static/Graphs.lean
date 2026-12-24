import Lumii.PlaneCut.Trace.Graphs
import Lumii.PlaneCut.Trace.Static.Point
import Lumii.PlaneCut.Trace.Static.Root
import Lumii.PlaneCut.Trace.Static.Quotient

/-! Lower and upper sides share one height expression. Only the comparisons
change between open and closed membership. -/

namespace Lumii.PlaneCut.Trace.Static

variable {K Q : Type} [Channels K] {a : Scalar K Q} {t : Term K} {X : Value a}

def height (t : Term K) : Term K :=
  Term.param.add (Term.param.mul (Term.param.sub (t.sub Term.param).sq).sqrt)

theorem rep_height (s : Q → Side) (ht : t.Rep X) :
    (height t).Rep (Trace.height s X) := by
  have hdx : Term.Rep _ _ := ht.sub (Term.rep_param (fun q => (support (s q)).1 0))
  have hrad : Term.Rep _ _ := Term.Rep.sub (Term.rep_param (fun q => (support (s q)).2)) hdx.sq
  have hoffset : Term.Rep _ _ := Term.Rep.mul (Term.rep_param (fun q => direction (s q))) hrad.sqrt
  have hy : Term.Rep (K := K) _ _ := Term.rep_param (fun q => (support (s q)).1 1)
  unfold Trace.height
  intro S T r
  exact Term.Rep.copy (hy.add hoffset) _ r

theorem rep_lower (c : Q → Trapezoid) (ht : t.Rep X) :
    (height t).Rep (Trace.lower c X) :=
  Term.Rep.copy (rep_height (fun q => (c q).bottom) ht) fun _ q => by rw [(c q).lower]

theorem rep_upper (c : Q → Trapezoid) (ht : t.Rep X) :
    (height t).Rep (Trace.upper c X) :=
  Term.Rep.copy (rep_height (fun q => (c q).top) ht) fun _ q => by rw [(c q).upper]

variable {v : Position K Q} {p : Point K} {V : Located v}

def inRegion (p : Point K) : Code K :=
  let x := p.coord 0
  let y := p.coord 1
  (Term.param.lt x).both ((x.lt Term.param).both (((height x).lt y).both (y.lt (height x))))

theorem rep_inRegion (c : Q → Trapezoid) (hp : p.Rep V) :
    Represents (inRegion p) (Trace.inRegion c V) := by
  have hl := Term.Rep.lt (Term.rep_param (fun q => (c q).band.lo)) (hp 0)
  have hr := Term.Rep.lt (hp 0) (Term.rep_param (fun q => (c q).band.hi))
  exact hl.both (hr.both ((Term.Rep.lt (rep_lower c (hp 0)) (hp 1)).both
    (Term.Rep.lt (hp 1) (rep_upper c (hp 0)))))

def inClosed (p : Point K) : Code K :=
  let x := p.coord 0
  let y := p.coord 1
  (Term.param.le x).both ((x.le Term.param).both (((height x).le y).both (y.le (height x))))

theorem rep_inClosed (c : Q → Trapezoid) (hp : p.Rep V) :
    Represents (inClosed p) (Trace.inClosed c V) := by
  have hl := Term.Rep.le (Term.rep_param (fun q => (c q).band.lo)) (hp 0)
  have hr := Term.Rep.le (hp 0) (Term.rep_param (fun q => (c q).band.hi))
  exact hl.both (hr.both ((Term.Rep.le (rep_lower c (hp 0)) (hp 1)).both
    (Term.Rep.le (hp 1) (rep_upper c (hp 0)))))

end Lumii.PlaneCut.Trace.Static
