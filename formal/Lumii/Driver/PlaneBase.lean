import Lumii.Driver.Planar
import Lumii.Driver.Rows
import Lumii.Driver.Iterate

/-! Probe the centres of zero-radius rows in input order. -/

open Lumii.Reduction Lumii.SphereChart
open scoped Classical

namespace Lumii.Driver
noncomputable section
variable {X : Type} {I : X → Type} [∀ x, Fintype (I x)]

theorem plane (L : (x : X) → List (I x)) (hL : Enumerates L)
    (p : (x : X) → I x → Plane) (r : (x : X) → I x → ℝ)
    (s : (x : X) → I x → Bool) (w : (x : X) → I x → ℝ) (hw : ∀ x i, 0 ≤ w x i) :
    Computes 2 (blank X) (tape L (ballRows p r s w))
      (fun x => (planeBase (L x) (p x) (r x) (s x)).run (w x)) := by
  let b := ballRows p r s w
  let view := fun t : Σ x, I x => b t.1 t.2
  let C x := planeChart (p x) (r x) (s x)
  have i := Circuit.refl view
  have v := i.snd.fst
  have f := i.snd.snd.fst
  have g := i.snd.snd.snd
  have zero := Circuit.zero view
  have pos := zero.lt v
  have eq := v.eq zero
  have hc : Computes 2 (blank X) (tape L b) (fun x => (C x).result (w x)) :=
    planar L hL C w hw
      (i.fst.row (pos.cond v.sq (Circuit.one view)).sqrt
        ((pos.and f.isTrue).weight g) ((pos.and f.isFalse).weight g))
      ((eq.and f.isFalse).weight g) (Circuit.refl (fun t : X × Plane => t.2))
  let Q x i := (p x i,balls (p x) (r x) (s x) (w x) (p x i))
  have hp := probeBalls (I := fun t : Σ x, I x => I t.1)
    (fun t => L t.1) (fun t => hL t.1) (fun t => p t.1) (fun t => r t.1)
    (fun t => s t.1) (fun t => w t.1) i.fst
  exact filtered_offers (b := b) (offer := Q) L (fun x i => r x i = 0) eq hc hp

end
end Lumii.Driver
