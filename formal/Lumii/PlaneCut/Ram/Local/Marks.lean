import Lumii.PlaneCut.Ram.Local.Contact
import Lumii.PlaneCut.Wall.Fibre

/-!
Group coincident graph tokens and clipping incidences by their actual
numerical fields. Both extremal branches are candidates. The marking
test rejects extraneous contact roots before columns are constructed.
-/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter Wall
open scoped Classical

variable {E : Env} {p : Path E} {c : E.Dom → Trapezoid} {H : E.Dom → Finset Key}

private theorem bits (p : Path E) : Bunch p (Frozen p) (fun _ => (Finset.univ : Finset Bool)) := by
  have h : Bunch p (Frozen p) (fun _ => ({true,false} : Finset Bool)) :=
    (Bunch.singleton (Frozen.const p false)).insert (Frozen.const p true)
  exact h.congr (Eventually.of_forall fun _ => by ext b; cases b <;> simp)

theorem Region.tokens (hc : Region p c) (h : Bunch p (Site p) H) :
    Bunch p (Bound p) (fun x => Wall.tokens (c x) (H x)) :=
  (((h.product (bits p)).image (Q := Bound p) (fun _ t => Side.arc t.1 t.2)
    (fun _ ht => Bound.arc ht.1 ht.2)).insert hc.top).insert hc.bottom

abbrev Mark (p : Path E) := Both (Bound p) (Number p)

private theorem tips {a} (ha : Site p a) :
    Bunch p (Mark p) (fun x =>
      ((Finset.univ : Finset Bool) ×ˢ {(a x).1 0 + Real.sqrt (a x).2,
        (a x).1 0 - Real.sqrt (a x).2}).image (fun z => (Side.arc (a x) z.1,z.2))) := by
  have h := (Bunch.singleton (p := p) ((ha.1 0).sub ha.2.sqrt)).insert ((ha.1 0).add ha.2.sqrt)
  exact ((bits p).product h).image _ fun _ hz => ⟨Bound.arc ha hz.1,hz.2⟩

private def hit (k : Key) (v : Plane) := (Side.arc k (decide (k.1 1 < v 1)), v 0)

private theorem hits {a V} (ha : Site p a) (hv : Bunch p (Point p) V) :
    Bunch p (Mark p) (fun x => (V x).image (hit (a x))) :=
  hv.image _ fun _ ht => ⟨Bound.arc ha (((ha.1 1).lt (ht 1)).decide),ht 0⟩

private theorem candidates (hc : Region p c) (h : Bunch p (Site p) H) :
    Bunch p (Mark p) (fun x =>
      ((H x).biUnion fun k =>
        ((Finset.univ : Finset Bool) ×ˢ {k.1 0 + Real.sqrt k.2, k.1 0 - Real.sqrt k.2}).image
          (fun z => (Side.arc k z.1,z.2)) ∪
        ((sidePoints k (c x).bottom).image (hit k) ∪
          (sidePoints k (c x).top).image (hit k))) ∪
      (((H x ×ˢ H x).filter (fun z => finiteMeet (c x).band.region z.1 z.2)).biUnion fun z =>
        (pairPoints z.1 z.2).image (hit z.1))) := by
  refine Bunch.union (h.biUnion _ ?_) ?_
  · intro a ha
    exact (tips ha).union ((hits ha (ha.sides hc.bottom)).union (hits ha (ha.sides hc.top)))
  · have hh := (h.product h).filter (fun x z => finiteMeet (c x).band.region z.1 z.2)
      (fun _ hz => hc.meets hz.1 hz.2)
    exact hh.biUnion _ (fun _ hz => hits hz.1 (Site.pairs hz.1 hz.2))

theorem Region.marks (hc : Region p c) (h : Bunch p (Site p) H) :
    Bunch p (Mark p) (fun x => Wall.marks (c x) (H x)) := by
  refine (candidates hc h).filter (fun x z =>
    rad z.1 z.2 = 0 ∨ (0 < rad z.1 z.2 ∧ ∃ t ∈ Wall.tokens (c x) (H x),
      0 ≤ rad t z.2 ∧ z.1 ≠ t ∧ z.1.height z.2 = t.height z.2)) ?_
  intro z hz
  have hr := Bound.rad hz.1 hz.2
  refine (hr.eq (.zero p)).or (((Number.zero p).lt hr).and ?_)
  refine (hc.tokens h).ex _ ?_
  intro t ht
  exact ((Number.zero p).le (ht.rad hz.2)).and (((Bound.same p hz.1 ht).not).and
    ((Bound.height hz.1 hz.2).eq (ht.height hz.2)))

theorem Region.columns (hc : Region p c) (h : Bunch p (Site p) H) :
    Bunch p (Number p) (fun x => Wall.columns (c x) (H x)) :=
  (((hc.marks h).image (Q := Number p) (fun _ => Prod.snd)
    (fun _ hz => hz.2)).insert hc.hi).insert hc.lo

end
end Lumii.PlaneCut.Ram.Local
