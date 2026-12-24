import Lumii.Driver.Build.Pole
import Lumii.Driver.Build.Iterate
import Lumii.Driver.Build.Planar

/-! Compile the cap chart, then offer the pole and each label's point in order. -/

open Lumii.Reduction Lumii.SphereChart Lumii.CapTransfer Lumii.PlaneCut Lumii.PlaneCut.Ram
open scoped Classical InnerProductSpace

namespace Lumii.Driver.Build

def capPlanarCode (M : Scan.Machine) : Cmd Unit (Space × ℝ) :=
  let i := Net.refl (CapRow 3)
  let v := i.fst
  let t := i.snd.fst
  let g := i.snd.snd
  let reg := v.regular t
  let test := (v.coord 2).lt t
  let center := reg.cond (v.circleCenter t) (Net.vzero (CapRow 3) 2)
  let sqrad := reg.cond (v.radiusSq t) (Net.one (CapRow 3))
  planarCode M
    (center.row sqrad.sqrt ((reg.and test).weight g) ((reg.and test.not).weight g))
    ((t.le v.norm.neg).weight g) (Net.refl Plane).lift

def orientedCode (M : Scan.Machine) : Cmd Unit (Space × ℝ) :=
  let j := Net.refl ((Space × ℝ) × (Space × ℝ))
  let first := ((capPlanarCode M).pair (Net.north Unit).probeCaps).seq (j.fst.best j.snd).compute
  let i := Net.refl (CapRow 3)
  let point := (i.fst.singleton i.snd.fst).cond i.fst.tip (Net.north (CapRow 3))
  first.offers point.probeCaps

def capCode (M : Scan.Machine) : Cmd Unit (Space × ℝ) :=
  let i := Net.refl (Space × CapRow 3)
  let frame := ((i.fst.vsub (Net.north (Space × CapRow 3))).reflect i.snd.fst).pair i.snd.snd
  let run := ((orientedCode M).before (Net.unit Space)).onTape frame
  let j := Net.refl (Space × (Space × ℝ))
  let back := (j.fst.vsub (Net.north (Space × (Space × ℝ)))).reflectSymm j.snd.fst
  poleCode.seq (run.after (back.pair j.snd.snd))

variable {X : Type} {I : X → Type} [∀ x, Fintype (I x)]
  (L : (x : X) → List (I x)) (hL : Enumerates L)
  (u : (x : X) → I x → Space) (b w : (x : X) → I x → ℝ)
  (hw : ∀ x i, 0 ≤ w x i)
  (hoff : ∀ x i, IsRegular (u x) (b x) i → u x i 2 ≠ b x i)

include hL hw

theorem capPlanar :
    (capPlanarCode Fast.solver).Rep 2 (blank X) (tape L (capRows u b w))
      (fun x => (capChart (u x) (b x) (hoff x)).result (w x)) := by
  let B := capRows u b w
  let view := fun t : Σ x, I x => B t.1 t.2
  have i := Net.Rep.refl view
  have v := i.fst
  have t := i.snd.fst
  have g := i.snd.snd
  have reg := v.regular t
  have test := (v.coord 2).lt t
  have center := reg.cond (v.circleCenter t) (Net.Rep.vzero view 2)
  have sqrad := reg.cond (v.radiusSq t) (Net.Rep.one view)
  exact Build.planar (b := B) L hL (fun x => capChart (u x) (b x) (hoff x)) w hw
    (center.row sqrad.sqrt ((reg.and test).weight g) ((reg.and test.not).weight g))
    ((t.le v.norm.neg).weight g) (Net.Rep.refl (fun t : X × Plane => t.2)).lift

theorem oriented :
    (orientedCode Fast.solver).Rep 2 (blank X) (tape L (capRows u b w))
      (fun x => (framed (L x) (u x) (b x) (hoff x)).run (w x)) := by
  let head x := (capChart (u x) (b x) (hoff x)).result (w x)
  let alt x := (north,caps (u x) (b x) (w x) north)
  let point x i := capPoint (u x) (b x) (some i)
  let f x i := (point x i,caps (u x) (b x) (w x) (point x i))
  let B := capRows u b w
  have hn := Build.probeCaps L hL u b w (Net.Rep.north (blank X))
  have ih := Net.Rep.refl (fun x => (head x,alt x))
  have first := ((capPlanar L hL u b w hw hoff).pair (hn.weaken (j := 2) (by decide))).seq
    ((ih.fst.best ih.snd).compute (tape L B) 2)
  let view := fun t : Σ x, I x => B t.1 t.2
  have i := Net.Rep.refl view
  have ht := (i.fst.singleton i.snd.fst).cond i.fst.tip (Net.Rep.north view)
  have rest := Build.probeCaps (I := fun t : Σ x, I x => I t.1)
    (fun t => L t.1) (fun t => hL t.1) (fun t => u t.1) (fun t => b t.1)
    (fun t => w t.1) ht
  apply (Build.offers (b := B) (offer := f) L first rest).congr
  intro x
  simp only [framed,Search.run,scan,List.foldl_cons,List.foldl_map]
  rfl

theorem capMachine :
    (capCode Fast.solver).Rep 2 (blank X) (tape L (capRows u b w))
      (fun x => (capBase (L x) (u x) (b x)).run (w x)) := by
  let q x := chosenPole (u x) (b x)
  let U x i := chosenFrame (u x) (b x) (u x i)
  let E x := (framed (L x) (U x) (b x) (frame_off (u x) (b x))).run (w x)
  let view := fun t : Σ x, I x => (q t.1,capRows u b w t.1 t.2)
  have i := Net.Rep.refl view
  have hc := ((i.fst.vsub (Net.Rep.north view)).reflect i.snd.fst).pair i.snd.snd
  have run := Build.onTape (a := q) (b := capRows u b w) (c := capRows U b w) (h := E) L (by decide)
    ((oriented L hL U b w hw (fun x => frame_off (u x) (b x))).before (Net.Rep.unit q)) hc
  refine ((pole L hL u b w).weaken (j := 2) (by decide)).seq (run.after ?_)
  let args x := (q x,E x)
  have j := Net.Rep.refl args
  have back := (j.fst.vsub (Net.Rep.north args)).reflectSymm j.snd.fst
  apply (back.pair j.snd.snd).congr
  intro x
  rw [capBase,Search.run_map]
  rfl

end Lumii.Driver.Build
