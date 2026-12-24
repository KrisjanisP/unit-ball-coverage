import Lumii.Driver.Build.Aggregate
import Lumii.Driver.Build.Chart
import Lumii.Driver.Build.Rows

/-! Compile the two coordinate scans and the test for admissibility of north. -/

open Lumii.SphereChart
open scoped Classical

namespace Lumii.Driver.Build

def firstCoordCode : Cmd Unit ℝ :=
  let i := Net.refl (Unit × CapRow 3)
  let v := i.snd.fst
  let t := i.snd.snd.fst
  let z := Net.zero (Unit × CapRow 3)
  let test := (v.regular t).and (((v.coord 2).eq t).and ((v.coord 1).eq z))
  (test.cond (t.div (v.coord 0)) z).upper

def secondCoordCode : Cmd ℝ ℝ :=
  let i := Net.refl (ℝ × CapRow 3)
  let v := i.snd.fst
  let t := i.snd.snd.fst
  let z := Net.zero (ℝ × CapRow 3)
  let hc := (((v.circleCenter t).coord 1).add (Net.one (ℝ × CapRow 3))).add (v.radiusSq t)
  let hl := (t.sub ((v.coord 0).mul i.fst)).div (v.coord 1)
  let y := ((v.coord 2).eq t).not.cond hc (((v.coord 1).eq z).not.cond hl z)
  ((v.regular t).cond y z).upper

def coordinatesCode : Cmd Unit Plane :=
  let i := Net.refl (ℝ × ℝ)
  firstCoordCode.seq (secondCoordCode.after (i.fst.plane i.snd))

def poleCode : Cmd Unit Space :=
  let i := Net.refl (Unit × CapRow 3)
  let v := i.snd.fst
  let t := i.snd.snd.fst
  let h := ((v.regular t).and ((v.coord 2).eq t)).not.every
  let j := Net.refl (Bool × Plane)
  (h.pair coordinatesCode).seq ((j.fst.isTrue.cond (Net.north (Bool × Plane)) j.snd.lift).compute)

variable {X : Type} {I : X → Type} [∀ x, Fintype (I x)]
  (L : (x : X) → List (I x)) (hL : Enumerates L)
  (u : (x : X) → I x → Space) (b w : (x : X) → I x → ℝ)

include hL

theorem firstCoord :
    firstCoordCode.Rep 1 (blank X) (tape L (capRows u b w)) (fun x => scanX (u x) (b x)) := by
  have i := Net.Rep.refl (fun t : Σ x, I x => ((),capRows u b w t.1 t.2))
  have v := i.snd.fst
  have t := i.snd.snd.fst
  have z := Net.Rep.zero (fun t : Σ x, I x => ((),capRows u b w t.1 t.2))
  have test := (v.regular t).and (((v.coord 2).eq t).and ((v.coord 1).eq z))
  exact Build.upper L hL (fun x => verticalBound (u x) (b x)) (test.cond (t.div (v.coord 0)) z)

theorem secondCoord (f : X → ℝ) :
    secondCoordCode.Rep 1 f (tape L (capRows u b w)) (fun x => scanY (u x) (b x) (f x)) := by
  let view := fun t : Σ x, I x => (f t.1,capRows u b w t.1 t.2)
  have i := Net.Rep.refl view
  have v := i.snd.fst
  have t := i.snd.snd.fst
  have z := Net.Rep.zero view
  have hc := (((v.circleCenter t).coord 1).add (Net.Rep.one view)).add (v.radiusSq t)
  have hl := (t.sub ((v.coord 0).mul i.fst)).div (v.coord 1)
  have y := ((v.coord 2).eq t).not.cond hc (((v.coord 1).eq z).not.cond hl z)
  exact Build.upper L hL (fun x => heightBound (u x) (b x) (f x)) ((v.regular t).cond y z)

theorem coordinates :
    coordinatesCode.Rep 1 (blank X) (tape L (capRows u b w))
      (fun x => scanPoint (u x) (b x)) := by
  let f x := scanX (u x) (b x)
  let g x := scanY (u x) (b x) (f x)
  have i := Net.Rep.refl (fun x => (f x,g x))
  exact (firstCoord L hL u b w).seq ((secondCoord L hL u b w f).after (i.fst.plane i.snd))

theorem pole :
    poleCode.Rep 1 (blank X) (tape L (capRows u b w)) (fun x => chosenPole (u x) (b x)) := by
  let P (x : X) (i : I x) := |b x i| < ‖u x i‖ → u x i 2 ≠ b x i
  have i := Net.Rep.refl (fun t : Σ x, I x => ((),capRows u b w t.1 t.2))
  have v := i.snd.fst
  have t := i.snd.snd.fst
  have h := Build.every (a := blank X) (b := capRows u b w) L hL P
    (((v.regular t).and ((v.coord 2).eq t)).not.congr (fun _ => not_and))
  let view := fun x => (@decide (∀ j, P x j) (Classical.propDecidable _),scanPoint (u x) (b x))
  have j := Net.Rep.refl view
  have test := j.fst.isTrue.congr (q := fun x => ∀ i, P x i) fun _ =>
    @decide_eq_true_iff _ (Classical.propDecidable _)
  exact (h.pair (coordinates L hL u b w)).seq
    ((test.cond (Net.Rep.north view) j.snd.lift).compute _ 1)

end Lumii.Driver.Build
