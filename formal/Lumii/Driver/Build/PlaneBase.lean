import Lumii.Driver.Build.Chart
import Lumii.Driver.Build.Iterate
import Lumii.Driver.Build.Planar
import Lumii.Driver.Build.Rows

/-! Start with the planar chart and offer zero-radius centres in input order. -/

open Lumii.PlaneCut.Ram Lumii.Reduction Lumii.SphereChart
open scoped Classical

namespace Lumii.Driver.Build

def planeCode (M : Scan.Machine) : Cmd Unit (Plane × ℝ) :=
  let i := Net.refl (BallRow 2)
  let v := i.snd.fst
  let f := i.snd.snd.fst
  let g := i.snd.snd.snd
  let zero := Net.zero (BallRow 2)
  let pos := zero.lt v
  let eq := v.eq zero
  let row := i.fst.row (pos.cond v.sq (Net.one (BallRow 2))).sqrt
    ((pos.and f.isTrue).weight g) ((pos.and f.isFalse).weight g)
  let first := planarCode M row ((eq.and f.isFalse).weight g) (Net.refl Plane)
  first.filteredOffers eq i.fst.probeBalls

variable {X : Type} {I : X → Type} [∀ x, Fintype (I x)]

theorem plane (L : (x : X) → List (I x)) (hL : Enumerates L)
    (p : (x : X) → I x → Plane) (r : (x : X) → I x → ℝ)
    (s : (x : X) → I x → Bool) (w : (x : X) → I x → ℝ) (hw : ∀ x i, 0 ≤ w x i) :
    (planeCode Fast.solver).Rep 2 (blank X) (tape L (ballRows p r s w))
      (fun x => (planeBase (L x) (p x) (r x) (s x)).run (w x)) := by
  let b := ballRows p r s w
  let view := fun t : Σ x, I x => b t.1 t.2
  let C x := planeChart (p x) (r x) (s x)
  have i := Net.Rep.refl view
  have v := i.snd.fst
  have f := i.snd.snd.fst
  have g := i.snd.snd.snd
  have zero := Net.Rep.zero view
  have pos := zero.lt v
  have eq := v.eq zero
  have hc := Build.planar (b := b) L hL C w hw
    (i.fst.row (pos.cond v.sq (Net.Rep.one view)).sqrt
      ((pos.and f.isTrue).weight g) ((pos.and f.isFalse).weight g))
    ((eq.and f.isFalse).weight g) (Net.Rep.refl (fun t : X × Plane => t.2))
  let Q x i := (p x i,balls (p x) (r x) (s x) (w x) (p x i))
  have hp := Build.probeBalls (I := fun t : Σ x, I x => I t.1)
    (fun t => L t.1) (fun t => hL t.1) (fun t => p t.1) (fun t => r t.1)
    (fun t => s t.1) (fun t => w t.1) i.fst
  exact Build.filtered_offers (b := b) (offer := Q) L (fun x i => r x i = 0) eq hc hp

end Lumii.Driver.Build
