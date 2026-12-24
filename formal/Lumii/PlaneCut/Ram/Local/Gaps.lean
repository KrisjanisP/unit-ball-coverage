import Lumii.PlaneCut.Ram.Local.Geo
import Lumii.PlaneCut.Ram.Local.Bunch
import Lumii.PlaneCut.Wall.Fibre

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter Wall
open scoped Classical

variable {E : Env} {p : Path E} {c : E.Dom → Trapezoid} {H : E.Dom → Finset Key}

private theorem withinAt (hc : Region p c) {t} (ht : Number p t) :
    Settled p (fun x => t x ∈ Set.Ioo (c x).band.lo (c x).band.hi) :=
  (hc.lo.lt ht).and (ht.lt hc.hi)

theorem Region.good (hc : Region p c) (ht : Bunch p (Bound p) (fun x => tokens (c x) (H x)))
    {g t} (hg : Both (Bound p) (Bound p) g) (ht' : Number p t) :
    Settled p (fun x => Good (c x) (H x) (g x) (t x)) := by
  have hg₁ : Bound p (fun x => (g x).1) := hg.1
  have hg₂ : Bound p (fun x => (g x).2) := hg.2
  have h₁ := hg₁.height ht'
  have h₂ := hg₂.height ht'
  have hlo := (Number.zero p).lt (hg₁.rad ht')
  have hhi := (Number.zero p).lt (hg₂.rad ht')
  have hlower := (Bound.same p hg₁ hc.bottom).or ((hc.lower ht').lt h₁)
  have hupper := (Bound.same p hg₂ hc.top).or (h₂.lt (hc.upper ht'))
  have hempty := ht.all (fun x s => Wall.clear (g x) s (t x)) (fun s hs =>
    (Bound.same p hs hg₁).not.imp ((Bound.same p hs hg₂).not.imp
      (((Number.zero p).le (hs.rad ht')).imp
        (((hs.height ht').lt h₁).or (h₂.lt (hs.height ht'))))))
  refine ((ht.mem (Bound.same p) hg₁).and ((ht.mem (Bound.same p) hg₂).and
    ((withinAt hc ht').and (hlo.and (hhi.and ((h₁.lt h₂).and
      (hlower.and (hupper.and hempty)))))))).congr ?_
  exact Eventually.of_forall fun _ =>
    ⟨fun ⟨l,r,w,lo,hi,b,lb,ub,e⟩ => ⟨l,r,w,lo,hi,b,lb,ub,e⟩,
      fun h => ⟨h.left,h.right,h.within,h.lo,h.hi,h.between,h.lower,h.upper,h.empty⟩⟩

-- Keep the common Region argument; the lone test only needs the represented tokens.
set_option linter.unusedVariables false in
theorem Region.loneAt (hc : Region p c) (ht : Bunch p (Bound p) (fun x => tokens (c x) (H x)))
    {s t} (hs : Bound p s) (ht' : Number p t) :
    Settled p (fun x => Wall.lone (c x) (H x) (t x) (s x)) :=
  ht.all (fun x u => 0 ≤ Wall.rad u (t x) → (s x).height (t x) = u.height (t x) → s x = u)
    (fun _ hu => ((Number.zero p).le (hu.rad ht')).imp
      (((hs.height ht').eq (hu.height ht')).imp (Bound.same p hs hu)))

theorem Region.insideAt (hc : Region p c) (ht : Bunch p (Bound p) (fun x => tokens (c x) (H x)))
    {s t} (hs : Bound p s) (ht' : Number p t) :
    Settled p (fun x => Wall.inside (c x) (H x) (s x) (t x)) :=
  (ht.mem (Bound.same p) hs).and ((withinAt hc ht').and
    (((Number.zero p).le (hs.rad ht')).and
      (((hc.lower ht').lt (hs.height ht')).and ((hs.height ht').lt (hc.upper ht')))))

private theorem levelsAt (hc : Region p c) (ht : Bunch p (Bound p) (fun x => tokens (c x) (H x)))
    {t} (ht' : Number p t) :
    Bunch p (Number p) (fun x => Wall.levels (c x) (H x) (t x)) := by
  unfold Wall.levels
  refine (ht.filter (fun x s => AtHeight (c x) (H x) (t x) s) (fun s hs => ?_)).image
    (fun x s => s.height (t x)) (fun _ hs => hs.height ht')
  exact ((ht.mem (Bound.same p) hs).and (((Number.zero p).le (hs.rad ht')).and
    (((hc.lower ht').le (hs.height ht')).and ((hs.height ht').le (hc.upper ht'))))).congr
      (Eventually.of_forall fun _ =>
        ⟨fun ⟨m,a,l,u⟩ => ⟨m,a,l,u⟩, fun h => ⟨h.token,h.active,h.lower,h.upper⟩⟩)

private theorem gapBunch {Y : E.Dom → Finset ℝ} (hY : Bunch p (Number p) Y) :
    Bunch p (Both (Number p) (Number p)) (fun x => Wall.gaps (Y x)) :=
  (hY.product hY).filter (fun x q => q.1 < q.2 ∧ ∀ z ∈ Y x, z ∉ Set.Ioo q.1 q.2)
    (fun q hq => (hq.1.lt hq.2).and
      (hY.all (fun x z => z ∉ Set.Ioo (q x).1 (q x).2)
        (fun _ hz => ((hq.1.lt hz).and (hz.lt hq.2)).not)))

theorem Region.walls (hc : Region p c) (ht : Bunch p (Bound p) (fun x => tokens (c x) (H x)))
    (hx : Bunch p (Number p) (fun x => columns (c x) (H x))) :
    Bunch p (Both (Number p) (Both (Number p) (Number p))) (fun x => Wall.walls (c x) (H x)) := by
  unfold Wall.walls
  refine (hx.filter (fun x u => u ∈ Set.Ioo (c x).band.lo (c x).band.hi)
    (fun _ hu => withinAt hc hu)).biUnion _ (fun t ht' => ?_)
  refine ((gapBunch (levelsAt hc ht ht')).filter (fun x q => Wall.blocked (c x) (H x) (t x) q)
    (fun q hq => ?_)).image (fun x q => (t x,q)) (fun _ hq => ⟨ht',hq⟩)
  exact ((ht.product ht).ex
    (fun x g => Good (c x) (H x) g (t x) ∧ g.1.height (t x) = (q x).1 ∧
      g.2.height (t x) = (q x).2)
    (fun _ hg => (hc.good ht hg ht').and
      (((hg.1.height ht').eq hq.1).and ((hg.2.height ht').eq hq.2)))).not

end
end Lumii.PlaneCut.Ram.Local
