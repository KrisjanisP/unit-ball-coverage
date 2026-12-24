import Lumii.Driver.Rows
import Lumii.Driver.Chart
import Lumii.Driver.Aggregate

/-!
Use the two coordinate bounds from `CapFrame` and the test for
admissibility of north. Each pass has linear time and workspace.
-/

open Lumii.Reduction Lumii.SphereChart
open scoped Classical

namespace Lumii.Driver
noncomputable section
variable {X : Type} {I : X → Type} [∀ x, Fintype (I x)]
  (L : (x : X) → List (I x)) (hL : Enumerates L)
  (u : (x : X) → I x → Space) (b w : (x : X) → I x → ℝ)

include hL

theorem firstCoord :
    Computes 1 (blank X) (tape L (capRows u b w)) (fun x => scanX (u x) (b x)) := by
  have i := Circuit.refl (fun t : Σ x, I x => ((),capRows u b w t.1 t.2))
  have v := i.snd.fst
  have t := i.snd.snd.fst
  have z := Circuit.zero (fun t : Σ x, I x => ((),capRows u b w t.1 t.2))
  have test := (v.regular t).and (((v.coord 2).eq t).and ((v.coord 1).eq z))
  exact upper L hL (fun x => verticalBound (u x) (b x)) (test.cond (t.div (v.coord 0)) z)

theorem secondCoord (f : X → ℝ) :
    Computes 1 f (tape L (capRows u b w)) (fun x => scanY (u x) (b x) (f x)) := by
  let view := fun t : Σ x, I x => (f t.1,capRows u b w t.1 t.2)
  have i := Circuit.refl view
  have v := i.snd.fst
  have t := i.snd.snd.fst
  have z := Circuit.zero view
  have hc := (((v.circleCenter t).coord 1).add (Circuit.one view)).add (v.radiusSq t)
  have hl := (t.sub ((v.coord 0).mul i.fst)).div (v.coord 1)
  have y := ((v.coord 2).eq t).not.cond hc (((v.coord 1).eq z).not.cond hl z)
  exact upper L hL (fun x => heightBound (u x) (b x) (f x)) ((v.regular t).cond y z)

theorem coordinates :
    Computes 1 (blank X) (tape L (capRows u b w)) (fun x => scanPoint (u x) (b x)) := by
  let f x := scanX (u x) (b x)
  let g x := scanY (u x) (b x) (f x)
  have i := Circuit.refl (fun x => (f x,g x))
  exact (firstCoord L hL u b w).seq ((secondCoord L hL u b w f).after (i.fst.plane i.snd))

theorem pole :
    Computes 1 (blank X) (tape L (capRows u b w)) (fun x => chosenPole (u x) (b x)) := by
  let P (x : X) (i : I x) := |b x i| < ‖u x i‖ → u x i 2 ≠ b x i
  have i := Circuit.refl (fun t : Σ x, I x => ((),capRows u b w t.1 t.2))
  have v := i.snd.fst
  have t := i.snd.snd.fst
  have h : Computes 1 (blank X) (tape L (capRows u b w))
      (fun x => decide (∀ j, P x j)) :=
    (every (a := blank X) (b := capRows u b w) L hL P
      (((v.regular t).and ((v.coord 2).eq t)).not.congr (by
      intro r
      exact not_and))).congr
        (fun _ => @Bool.decide_congr _ _ (Classical.propDecidable _) _ Iff.rfl)
  let view := fun x => (decide (∀ j, P x j),scanPoint (u x) (b x))
  have j := Circuit.refl view
  have test : Test view (fun x => ∀ i, P x i) :=
    j.fst.isTrue.congr fun _ => decide_eq_true_iff
  exact (h.pair (coordinates L hL u b w)).seq
    ((test.cond (Circuit.north view) j.snd.lift).compute _ 1)

end
end Lumii.Driver
