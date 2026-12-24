import Lumii.PlaneCut.Ram.Local.Geo
import Lumii.PlaneCut.Ram.Local.Compare
import Lumii.PlaneCut.Ram.Local.Series
import Lumii.PlaneCut.Ram.Generator.Scalar
import Lumii.PlaneCut.Ram.Generator.Table

/-!
The final table has to preserve the ordered rows, not just the family
of geometric masks. Compile the same direct recipes on a bounded list,
including the leading false pivot, then take the same right deduplication.
There is no parity assumption on this list.
-/

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter Trace
open scoped Classical

variable {E : Env} {p : Path E} {K : Type} [Channels K]

def Coords (p : Path E) (a : E.Dom → K) :=
  ∀ i, Number p (fun x => Channels.get i (a x))

theorem Site.coords {a} (h : Site p a) : Coords p a := by
  intro i
  by_cases z : i = 0
  · subst i; exact h.1 0
  by_cases o : i = 1
  · subst i; exact h.1 1
  simp only [read_key,z,o,ite_false]
  exact h.2

theorem Coords.pair {a b : E.Dom → K} (ha : Coords p a) (hb : Coords p b) :
    Coords p (fun x => (a x,b x)) := by
  intro i
  by_cases h : i%2 = 0
  · simpa only [read_pair,h,ite_true] using ha (i/2)
  · simpa only [read_pair,h,ite_false] using hb (i/2)

theorem Coords.calc (e : Calc .direct K) {a : E.Dom → K} (h : Coords p a) :
    Number p (fun x => e.val (a x)) := by
  induction e with
  | given bad _ => cases bad
  | lit t =>
    cases t with
    | zero => exact .zero p
    | one => exact .one p
    | negOne => simpa [Calc.val,Literal.val] using (Number.zero p).sub (Number.one p)
    | two => exact .two p
  | coord i => fin_cases i; exact h 0; exact h 1
  | radius => exact h 2
  | left e ih =>
    apply ih
    intro i
    simpa only [read_pair,show 2*i%2 = 0 by omega,ite_true,show 2*i/2 = i by omega] using h (2*i)
  | right e ih =>
    apply ih
    intro i
    simpa only [read_pair,show ¬ (2*i+1)%2 = 0 by omega,ite_false,
      show (2*i+1)/2 = i by omega] using h (2*i+1)
  | mul _ _ ih jh => exact (ih h).mul (jh h)
  | sub _ _ ih jh => exact (ih h).sub (jh h)
  | div _ _ ih jh => simpa only [Calc.val_div] using (ih h).div (jh h)

def Predicate (p : Path E) (g : E.Dom → Gate .direct K) :=
  ∀ a, Coords p a → Frozen p (fun x => (g x).read (a x))

private theorem basic (p : Path E) (t : Atom .direct K) : Predicate p (fun _ => t.gate) := by
  intro a ha
  cases t with
  | bit b => exact Frozen.const p b
  | sign s e =>
    have h := ha.calc e
    cases s with
    | zero => exact (h.eq (.zero p)).decide
    | pos => exact ((Number.zero p).lt h).decide
    | neg => exact (h.lt (.zero p)).decide

theorem gates (a : Recipe .direct K) {L : E.Dom → List K} (h : Series p (Coords p) L) :
    Series p (Predicate p) (fun x => a.build (L x)) := by
  induction a with
  | one t => exact Series.cons (basic p t) (Series.nil ..)
  | wild =>
    exact Series.cons (basic p (.bit true)) (Series.cons (basic p (.bit false)) (Series.nil ..))
  | neg a ih =>
    exact (ih h).map (fun _ => Gate.neg) fun _ hg k hk => (hg k hk).map (!·)
  | pair j a b ia ib =>
    refine ((ia h).product (ib h)).map (fun _ z => Gate.combine j z.1 z.2) ?_
    intro z hz k hk
    obtain ⟨v,hv⟩ := hz.1 k hk
    obtain ⟨w,hw⟩ := hz.2 k hk
    refine ⟨j.bit v w,?_⟩
    filter_upwards [hv,hw] with x e f
    simp only [Gate.read,e,f]
  | pivot a ih =>
    have hs := (h.product h).mono (R := Coords p) fun _ h => Coords.pair h.1 h.2
    refine Series.cons (basic p (.bit false)) ((h.product (ih hs)).map
      (fun _ z => Gate.fix z.1 z.2) ?_)
    intro z hz k hk
    exact (hz.2 _ (hk.pair hz.1)).map (!·)

theorem rows (a : Recipe .direct Key) {L : E.Dom → List Key} (h : Series p (Site p) L) :
    Series p (Series p (Site p)) (fun x => a.rows (L x)) := by
  have hg := gates a (h.mono (R := Coords p) fun _ hk => hk.coords)
  exact hg.map (fun x g => (L x).filter g.read) fun g ht =>
    h.filter (fun x => (g x).read) (fun _ hk => ht _ hk.coords)

theorem finish {L : E.Dom → List Key} (h : Series p (Site p) L) :
    Series p (Series p (Site p)) (fun x => (Trace.engine.finish (L x)).1) := by
  have hr := (rows cellMasks.recipe h).append (rows pairMasks.recipe h)
  refine (hr.dedup (Site.same p).series).congr (Eventually.of_forall fun x => ?_)
  rw [Trace.engine,Generator.finish_eq,(Recipe.mergeRows_spec ..).1]

end
end Lumii.PlaneCut.Ram.Local
