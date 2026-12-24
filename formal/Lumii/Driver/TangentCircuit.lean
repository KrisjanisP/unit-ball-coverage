import Lumii.Tangent.Rows
import Lumii.Driver.CapMachine
import Lumii.Driver.SiteCircuit

/-! Fixed-width circuits for the two tangent rows and linear passes for their shared header. -/

open Lumii.SphereChart Lumii.CapTransfer Lumii.SphereDepth Lumii.PlaneCut
open scoped Classical

namespace Lumii.Driver
noncomputable section

private theorem Circuit.tangentActive {X A : Type} [Pack A] {v : X → A}
    {u : X → Space} {b : X → ℝ} (hu : Circuit v u) (hb : Circuit v b) :
    Test v (fun x => (u x ≠ 0 ∧ b x = ‖u x‖) ∧ SphereDepth.tip (u x) ≠ SphereChart.north) :=
  (hu.singleton hb).and ((hu.tip.vsub (Circuit.north v)).nonzero.congr
    fun _ => sub_ne_zero)

theorem Circuit.tangentSlot {X A : Type} [Pack A] {I : X → Type} {v : X → A}
    {a : (x : X) → I x → Space} {b : (x : X) → I x → ℝ} {i : (x : X) → I x}
    (hu : Circuit v (fun x => a x (i x))) (hb : Circuit v (fun x => b x (i x))) :
    Circuit v (fun x => Tangent.slot (a x) (b x) (i x)) := by
  have p := hu.tip
  have d := (Circuit.one v).sub (p.coord 2)
  have proj := ((p.coord 0).div d).plane ((p.coord 1).div d)
  exact (hu.tangentActive hb).cond proj (Circuit.vzero v 2)

/-- Ordinary positive radius on the tape, squared radius in the geometry. -/
def tangentRow {I : Type} [Fintype I] (a : I → Space) (b w : I → ℝ) (r : ℝ)
    (j : I × Bool) : Input.Row :=
  ⟨(Tangent.center a b r j,Real.sqrt (Tangent.square a b r j)),
    Tangent.inside a b w j,Tangent.exterior a b w j⟩

def tangentHeader {I : Type} [Fintype I] (a : I → Space) (b w : I → ℝ) (r : ℝ) :=
  (r,Tangent.fence a b r,fullWeight a b w,
    Tangent.farWeight a b w + Tangent.total a b w,capWeight a b w north)

variable {X : Type} {I : X → Type} [∀ x, Fintype (I x)]
  (L : (x : X) → List (I x)) (hL : Enumerates L)
  (u : (x : X) → I x → Space) (b w : (x : X) → I x → ℝ) (r : X → ℝ)

omit [∀ x, Fintype (I x)] in
private theorem tangent_base {A : Type} [Pack A] {v : (Σ x, I x) → A} (k : Bool)
    (h : Circuit v (fun t => capRows u b w t.1 t.2)) (hr : Circuit v (fun t => r t.1)) :
    Circuit v (fun t => Tangent.baseCenter (u t.1) (b t.1) (r t.1) (t.2,k)) ∧
    Circuit v (fun t => Tangent.square (u t.1) (b t.1) (r t.1) (t.2,k)) := by
  have a := h.fst
  have d := h.snd.fst
  have reg := a.regular d
  have p : Circuit v (fun t => Tangent.slot (u t.1) (b t.1) t.2) :=
    Circuit.tangentSlot (I := fun t : Σ x, I x => I t.1)
      (a := fun t => u t.1) (b := fun t => b t.1) (i := Sigma.snd) a d
  have arm : Circuit v (fun t => Tangent.arm (r t.1) k) := by
    cases k
    · exact hr.div (Circuit.two v)
    · exact hr
  have moved := ((p.coord 0).add arm).plane (p.coord 1)
  exact ⟨reg.cond (a.circleCenter d) moved,reg.cond (a.radiusSq d) arm.sq⟩

include hL in
theorem tangent_header :
    Computes 1 r (tape L (capRows u b w))
      (fun x => tangentHeader (u x) (b x) (w x) (r x)) := by
  let view := fun t : Σ x, I x => (r t.1,capRows u b w t.1 t.2)
  have i := Circuit.refl view
  have a := i.snd.fst
  have d := i.snd.snd.fst
  have g := i.snd.snd.snd
  have z := Circuit.zero view
  obtain ⟨c,q⟩ := tangent_base u b w r true i.snd i.fst
  have size := total (a := r) (b := capRows u b w) L hL
    (fun x j => ‖Tangent.baseCenter (u x) (b x) (r x) (j,true)‖ +
      Real.sqrt (Tangent.square (u x) (b x) (r x) (j,true))) (c.norm.add q.sqrt)
  have full := total (a := r) (b := capRows u b w) L hL
    (fun x j => if IsFull (u x) (b x) j then w x j else 0) ((d.le a.norm.neg).cond g z)
  have far := total (a := r) (b := capRows u b w) L hL
    (fun x j => if IsRegular (u x) (b x) j then regOutside (u x) (b x) (w x) j else 0)
    ((a.regular d).cond (((a.coord 2).lt d).cond z g) z)
  have mass := total (a := r) (b := capRows u b w) L hL
    (fun x => Tangent.mass (u x) (b x) (w x)) ((a.tangentActive d).cond g z)
  have pole := probeCaps L hL u b w (Circuit.north r)
  have j := Circuit.refl (fun x =>
    (Tangent.farWeight (u x) (b x) (w x),Tangent.total (u x) (b x) (w x)))
  have delta := (far.pair mass).seq ((j.fst.add j.snd).compute _ 1)
  refine ((Circuit.refl r).compute _ 1).pair
    ((size.after ?_).pair (full.pair (delta.pair (pole.after ?_))))
  · exact (Circuit.one _).add (Circuit.refl _).snd
  · exact (Circuit.refl _).snd.snd

theorem tangent_row (k : Bool) :
    Circuit (fun t : Σ x, I x =>
      (tangentHeader (u t.1) (b t.1) (w t.1) (r t.1),capRows u b w t.1 t.2))
      (fun t => tangentRow (u t.1) (b t.1) (w t.1) (r t.1) (t.2,k)) := by
  let view := fun t : Σ x, I x =>
    (tangentHeader (u t.1) (b t.1) (w t.1) (r t.1),capRows u b w t.1 t.2)
  have i := Circuit.refl view
  have a := i.snd.fst
  have d := i.snd.snd.fst
  have g := i.snd.snd.snd
  have z := Circuit.zero view
  have reg := a.regular d
  have side := (a.coord 2).lt d
  have mass := (a.tangentActive d).cond g z
  obtain ⟨c,q⟩ := tangent_base u b w r k i.snd i.fst.fst
  have three : Circuit view (fun _ => (3 : ℝ)) :=
    (Circuit.natConst view 3).congr fun _ => by norm_num
  have shift := (three.mul i.fst.snd.fst).plane z
  have bit := Circuit.bool view k
  have center := (reg.and bit.isFalse).cond c (c.vadd shift)
  exact center.row q.sqrt (reg.cond (side.cond g z) (bit.isTrue.cond z mass))
    (reg.cond (side.cond z g) (bit.isTrue.cond mass z))

end
end Lumii.Driver
