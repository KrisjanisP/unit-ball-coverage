import Lumii.Driver.Planar
import Lumii.Driver.Pole
import Lumii.Driver.Iterate

/-!
Call the planar solver in admissible coordinates. The other offers are
the pole, followed by one point per label as in `Reduction.framed`.
-/

open Lumii.Reduction Lumii.SphereChart Lumii.CapTransfer Lumii.PlaneCut
open scoped Classical InnerProductSpace

namespace Lumii.Driver
noncomputable section
variable {X : Type} {I : X → Type} [∀ x, Fintype (I x)]
  (L : (x : X) → List (I x)) (hL : Enumerates L)
  (u : (x : X) → I x → Space) (b w : (x : X) → I x → ℝ)
  (hw : ∀ x i, 0 ≤ w x i)
  (hoff : ∀ x i, IsRegular (u x) (b x) i → u x i 2 ≠ b x i)

include hL hw

theorem capPlanar :
    Computes 2 (blank X) (tape L (capRows u b w))
      (fun x => (capChart (u x) (b x) (hoff x)).result (w x)) := by
  let view := fun t : Σ x, I x => capRows u b w t.1 t.2
  have i := Circuit.refl view
  have v := i.fst
  have t := i.snd.fst
  have g := i.snd.snd
  have reg := v.regular t
  have test := (v.coord 2).lt t
  have center := reg.cond (v.circleCenter t) (Circuit.vzero view 2)
  have sqrad := reg.cond (v.radiusSq t) (Circuit.one view)
  exact planar L hL (fun x => capChart (u x) (b x) (hoff x)) w hw
    (center.row sqrad.sqrt ((reg.and test).weight g) ((reg.and test.not).weight g))
    ((t.le v.norm.neg).weight g) (Circuit.refl (fun t : X × Plane => t.2)).lift

theorem oriented :
    Computes 2 (blank X) (tape L (capRows u b w))
      (fun x => (framed (L x) (u x) (b x) (hoff x)).run (w x)) := by
  let head x := (capChart (u x) (b x) (hoff x)).result (w x)
  let alt x := (north,caps (u x) (b x) (w x) north)
  let point x i := capPoint (u x) (b x) (some i)
  let f x i := (point x i,caps (u x) (b x) (w x) (point x i))
  let B := capRows u b w
  have hn := probeCaps L hL u b w (Circuit.north (blank X))
  have ih := Circuit.refl (fun x => (head x,alt x))
  have first : Computes 2 (blank X) (tape L B) (fun x => best (head x) (alt x)) :=
    ((capPlanar L hL u b w hw hoff).pair (hn.weaken (by decide))).seq
      ((ih.fst.best ih.snd).compute _ 2)
  let view := fun t : Σ x, I x => B t.1 t.2
  have i := Circuit.refl view
  have ht : Circuit view (fun t => point t.1 t.2) :=
    (i.fst.singleton i.snd.fst).cond i.fst.tip (Circuit.north view)
  have rest := probeCaps (I := fun t : Σ x, I x => I t.1)
    (fun t => L t.1) (fun t => hL t.1) (fun t => u t.1) (fun t => b t.1)
    (fun t => w t.1) ht
  apply (offers (b := B) (offer := f) L first rest).congr
  intro x
  simp only [framed,Search.run,scan,List.foldl_cons,List.foldl_map]
  rfl

theorem capMachine :
    Computes 2 (blank X) (tape L (capRows u b w))
      (fun x => (capBase (L x) (u x) (b x)).run (w x)) := by
  let q x := chosenPole (u x) (b x)
  let U x i := chosenFrame (u x) (b x) (u x i)
  let E x := (framed (L x) (U x) (b x) (frame_off (u x) (b x))).run (w x)
  let view := fun t : Σ x, I x => (q t.1,capRows u b w t.1 t.2)
  have i := Circuit.refl view
  have hc : Circuit view (fun t => capRows U b w t.1 t.2) :=
    ((i.fst.vsub (Circuit.north view)).reflect i.snd.fst).pair i.snd.snd
  have run : Computes 2 q (tape L (capRows u b w)) E :=
    Computes.onTape L (by decide)
      ((oriented L hL U b w hw (fun x => frame_off (u x) (b x))).before (Circuit.unit q)) hc
  refine (pole L hL u b w).weaken (j := 2) (by decide) |>.seq (run.after ?_)
  let args x := (q x,E x)
  have j := Circuit.refl args
  have back := (j.fst.vsub (Circuit.north args)).reflectSymm j.snd.fst
  apply (back.pair j.snd.snd).congr
  intro x
  rw [capBase,Search.run_map]
  rfl

end
end Lumii.Driver
