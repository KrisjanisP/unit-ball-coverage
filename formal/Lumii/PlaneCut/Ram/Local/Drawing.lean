import Lumii.PlaneCut.Ram.Local.Fibre
import Lumii.PlaneCut.Ram.Local.Order
import Lumii.PlaneCut.Direct.Records

/-!
Build the two output tapes. Vertex, arc and wall records are three
separately ordered runs. Child order is reversed by record, leaving
the ten coordinates within each saved cell in forward order.
-/

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter Wall Direct
open scoped Classical

variable {E : Env} {p : Path E} {c : E.Dom → Trapezoid} {H : E.Dom → Finset Key}

def Encoded (p : Path E) (F : E.Dom → List Cut) :=
  Frozen p (fun x => (F x).length) ∧ Series p (Number p) (fun x => flatten cutWords (F x))

theorem Encoded.append {F G : E.Dom → List Cut} (h : Encoded p F) (g : Encoded p G) :
    Encoded p (fun x => F x ++ G x) := by
  obtain ⟨i,hi⟩ := h.1
  obtain ⟨j,hj⟩ := g.1
  refine ⟨⟨i+j,?_⟩,(h.2.append g.2).congr (Eventually.of_forall fun x => ?_)⟩
  · filter_upwards [hi,hj] with x a b; rw [List.length_append,a,b]
  · simp only [flatten,List.flatMap_append]

theorem Encoded.congr {F G : E.Dom → List Cut} (h : Encoded p F)
    (he : ∀ᶠ x in p.F, F x = G x) : Encoded p G :=
  ⟨h.1.congr (he.mono fun _ e => congrArg List.length e),
   h.2.congr (he.mono fun _ e => congrArg _ e)⟩

private theorem xy_order (p : Path E) : Ordered p (XY p) :=
  (Number.ordered p).both (Number.ordered p)

private def arcWords (a : Strip Side) : Fin 6 → ℝ :=
  let k := branch a.1
  ![if k.2 then 3 else 2,k.1.1 0,k.1.1 1,k.1.2,a.2.1,a.2.2]

private theorem arcNumbers (a : E.Dom → Strip Side) (ha : Both (Bound p) (XY p) a)
    (i : Fin 6) : Number p (fun x => arcWords (a x) i) := by
  rcases ha with ⟨⟨y,_,he⟩ | ⟨k,u,hk,he⟩,hl,hr⟩
  · refine (show Number p (fun x =>
      (![2,0,0,0,(a x).2.1,(a x).2.2] : Fin 6 → ℝ) i) by
        fin_cases i <;> first | exact .two p | exact .zero p | exact hl | exact hr).congr ?_
    filter_upwards [he] with x h
    rw [arcWords,h]; rfl
  · have ht : Number p (fun _ => if u then 3 else 2) := by
      cases u
      · exact .two p
      · exact .nat p 3
    refine (show Number p (fun x =>
      (![if u then 3 else 2,(k x).1 0,(k x).1 1,(k x).2,(a x).2.1,(a x).2.2] :
        Fin 6 → ℝ) i) by
        fin_cases i <;> first
          | exact ht | exact hk.1 0 | exact hk.1 1
          | exact hk.2 | exact hl | exact hr).congr ?_
    filter_upwards [he] with x h
    rw [arcWords,h]; rfl

theorem Region.cuts (hc : Region p c) (h : Bunch p (Site p) H) :
    Encoded p (fun x => Direct.cuts (H x) (c x)) := by
  rcases h.isEmpty with he|he
  · have ht : Encoded p (fun _ => []) := ⟨.const p 0,.nil ..⟩
    exact ht.congr (he.mono fun _ e => by simp [Direct.cuts,e])
  have hv := (hc.nodes h).emitWords (xy_order p)
    (fun _ z => Cut.vertex (point z.val.1 z.val.2)) cutWords
    (fun z => ![0,z.1,z.2,0,0,0]) (fun _ _ => rfl)
    (by intro a ha i; fin_cases i <;> first | exact Number.zero p | exact ha.1 | exact ha.2)
  have ha := (hc.arcs h).emitWords ((Bound.ordered p).both (xy_order p))
    (fun _ z => Cut.edge (.arc (branch z.val.1).1 (branch z.val.1).2 z.val.2.1 z.val.2.2
      (arc_spec z).1 (curve_rad z))) cutWords arcWords (fun _ _ => rfl) arcNumbers
  have hw := (hc.walls (hc.tokens h) (hc.columns h)).emitWords
    ((Number.ordered p).both (xy_order p))
    (fun _ w => Cut.edge (.wall w.val.1 w.val.2.1 w.val.2.2
      (Finset.mem_filter.mp (Wall.wall_iff.mp w.property).2.2.1).2.1)) cutWords
    (fun w => ![1,w.1,0,0,w.2.1,w.2.2]) (fun _ _ => rfl)
    (by
      intro a ha i
      fin_cases i <;> first
        | exact Number.one p | exact Number.zero p
        | exact ha.1 | exact ha.2.1 | exact ha.2.2)
  exact ((Encoded.append hv ha).append hw).congr
    (he.mono fun x e => by rw [Direct.cuts,ite_eq_right e])

private theorem sideNumbers {s} (hs : Bound p s) :
    Number p (fun x => Conflict.sign (s x)) ∧
    Number p (fun x => Conflict.centre (s x) 0) ∧
    Number p (fun x => Conflict.centre (s x) 1) ∧
    Number p (fun x => Conflict.rad (s x)) := by
  rcases hs with ⟨y,hy,he⟩ | ⟨k,u,hk,he⟩
  · exact ⟨(Number.zero p).congr (he.mono fun _ e => by rw [e]; rfl),
      (Number.zero p).congr (he.mono fun _ e => by rw [e]; rfl),
      hy.congr (he.mono fun _ e => by rw [e]; rfl),
      (Number.zero p).congr (he.mono fun _ e => by rw [e]; rfl)⟩
  · have ht : Number p (fun _ => if u then 1 else -1) := by
      cases u
      · simpa using (Number.zero p).sub (Number.one p)
      · exact .one p
    exact ⟨ht.congr (he.mono fun _ e => by rw [e]; rfl),
      (hk.1 0).congr (he.mono fun _ e => by rw [e]; rfl),
      (hk.1 1).congr (he.mono fun _ e => by rw [e]; rfl),
      hk.2.congr (he.mono fun _ e => by rw [e]; rfl)⟩

private def shape (z : Strip Gap) : Fin 10 → ℝ :=
  ![z.2.1,z.2.2,Conflict.sign z.1.1,Conflict.centre z.1.1 0,
    Conflict.centre z.1.1 1,Conflict.rad z.1.1,Conflict.sign z.1.2,
    Conflict.centre z.1.2 0,Conflict.centre z.1.2 1,Conflict.rad z.1.2]

private theorem shapeNumbers {z : E.Dom → Strip Gap} (h : Both (Both (Bound p) (Bound p)) (XY p) z)
    (i : Fin 10) : Number p (fun x => shape (z x) i) := by
  obtain ⟨a,b,c,d⟩ := sideNumbers h.1.1
  obtain ⟨e,f,g,j⟩ := sideNumbers h.1.2
  fin_cases i <;> first
    | exact h.2.1 | exact h.2.2 | exact a | exact b | exact c
    | exact d | exact e | exact f | exact g | exact j

theorem Region.children (hc : Region p c) (h : Bunch p (Site p) H) :
    let U := fun x => (drawing.pieces (H x) (c x)).map Cell.save
    Frozen p (fun x => (U x).length) ∧
      Series p (Number p) (fun x => flatten cellWords (U x).reverse) := by
  rcases h.isEmpty with he|he
  · have hr : Series p (Number p) (fun x => List.ofFn (cellWords (Cell.save (c x)))) :=
      Series.ofFn _ (shapeNumbers (z := fun x =>
        (((c x).bottom,(c x).top), (c x).band.lo,(c x).band.hi))
        ⟨⟨hc.bottom,hc.top⟩,hc.lo,hc.hi⟩)
    exact ⟨⟨1,he.mono fun _ e => by simp [drawing,e]⟩,
      hr.congr (he.mono fun _ e => by simp [drawing,e,flatten])⟩
  have hr := (hc.faces h).records (((Bound.ordered p).both (Bound.ordered p)).both (xy_order p))
  have hs := hr.reverse.flatMap (Q := Number p) (fun _ z => List.ofFn (shape z))
    (fun _ hz => Series.ofFn _ (shapeNumbers hz))
  refine ⟨hr.length.congr ?_,hs.congr ?_⟩
  · filter_upwards [he] with x e
    simp only [drawing,ite_eq_right e,Wall.children,emit,List.length_map]
  · filter_upwards [he] with x e
    simp only [drawing,ite_eq_right e,Wall.children,emit,flatten,← List.map_reverse,
      List.flatMap_map]
    rfl

end
end Lumii.PlaneCut.Ram.Local
