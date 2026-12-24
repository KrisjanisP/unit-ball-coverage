import Lumii.PlaneCut.Ram.Local.Gaps
import Lumii.PlaneCut.Ram.Local.Marks

/-!
Use the finite column test of `Wall.strips`. This also handles two
different stops on the same column and isolated point contacts.
-/

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter Wall Set
open scoped Classical

variable {E : Env} {p : Path E} {c : E.Dom → Trapezoid} {H : E.Dom → Finset Key}

abbrev XY (p : Path E) := Both (Number p) (Number p)

theorem Region.ends (hc : Region p c) (h : Bunch p (Site p) H) :
    Bunch p (XY p) (fun x => Wall.ends (c x) (H x)) := by
  have hw := hc.walls (hc.tokens h) (hc.columns h)
  unfold Wall.ends
  refine hw.biUnion _ ?_
  intro w hw
  exact (Bunch.singleton (P := XY p) (a := fun x => ((w x).1,(w x).2.2))
    ⟨hw.1,hw.2.2⟩).insert (a := fun x => ((w x).1,(w x).2.1)) ⟨hw.1,hw.2.1⟩

theorem Region.breaks (hc : Region p c) (h : Bunch p (Site p) H) :
    Bunch p (Mark p) (fun x => Wall.breaks (c x) (H x)) := by
  have ht := hc.tokens h
  unfold Wall.breaks
  refine (hc.marks h).union ((ht.product (hc.columns h)).filter _ ?_)
  intro z hz
  have he := (hc.ends h).mem ((Number.same p).both (Number.same p))
    (a := fun x => ((z x).2,(z x).1.height (z x).2)) ⟨hz.2,hz.1.height hz.2⟩
  exact ((Number.zero p).le (hz.1.rad hz.2)).and ((hc.loneAt ht hz.1 hz.2).and he)

theorem Region.nodes (hc : Region p c) (h : Bunch p (Site p) H) :
    Bunch p (XY p) (fun x => Wall.nodes (c x) (H x)) := by
  have hb := (hc.breaks h).filter (fun x z => inside (c x) (H x) z.1 z.2)
    (fun _ hz => hc.insideAt (hc.tokens h) hz.1 hz.2)
  unfold Wall.nodes
  exact hb.image _ fun _ hz => ⟨hz.2,hz.1.height hz.2⟩

theorem Bunch.strips {α : Type} {P : (E.Dom → α) → Prop} {S X}
    (hs : Bunch p P S) (hx : Bunch p (Number p) X) (U : E.Dom → α → Set ℝ)
    (hu : ∀ a t, P a → Number p t → Settled p (fun x => t x ∈ U x (a x))) :
    Bunch p (Both P (XY p)) (fun x => Wall.strips (S x) (X x) (U x)) := by
  unfold Wall.strips
  refine (hs.product (hx.product hx)).filter _ ?_
  intro z hz
  obtain ⟨ha,hl,hr⟩ := hz
  have hm := (hl.add hr).div (Number.two p)
  refine (hl.lt hr).and ((hu _ _ ha hl).not.and
    ((hu _ _ ha hr).not.and ((hu _ _ ha hm).and ?_)))
  exact hx.all _ fun _ ht => ((hl.lt ht).and (ht.lt hr)).imp (hu _ _ ha ht)

theorem Region.arcs (hc : Region p c) (h : Bunch p (Site p) H) :
    Bunch p (Both (Bound p) (XY p)) (fun x => Wall.arcs (c x) (H x)) := by
  have ht := hc.tokens h
  refine ht.strips (hc.columns h) (fun x => arcDomain (c x) (H x)) ?_
  intro s t hs hy
  have hm := (hc.breaks h).mem ((Bound.same p).both (Number.same p))
    (a := fun x => (s x,t x)) ⟨hs,hy⟩
  exact (hc.insideAt ht hs hy).and hm.not

theorem Region.faces (hc : Region p c) (h : Bunch p (Site p) H) :
    Bunch p (Both (Both (Bound p) (Bound p)) (XY p)) (fun x => Wall.faces (c x) (H x)) := by
  have ht := hc.tokens h
  exact (ht.product ht).strips (hc.columns h) (fun x => Wall.domain (c x) (H x))
    fun _ _ hg hy => hc.good ht hg hy

end
end Lumii.PlaneCut.Ram.Local
