import Lumii.Driver.Iterate
import Lumii.Driver.Interface

/-! Scan every ordered pair with a quadratic subroutine on the input
tape. Both loops use the same fixed initial offer. -/

open Lumii.Reduction

namespace Lumii.Driver

theorem twoScans {X B H : Type} [Pack B] [Pack H] {n : X → ℕ}
    {b : (x : X) → Fin (n x) → B} {z : X → H × ℝ}
    {offer : (x : X) → Fin (n x) → Fin (n x) → H × ℝ}
    (init : Circuit (blank X) z)
    (body : Computes 2 (fun t : Σ x, Fin (n x) × Fin (n x) => (b t.1 t.2.1,b t.1 t.2.2))
      (fun t => tape (order n) b t.1) (fun t => offer t.1 t.2.1 t.2.2)) :
    Computes 4 (blank X) (tape (order n) b)
      (fun x => scan (z x) (order n x) (fun i => scan (z x) (order n x) (offer x i))) := by
  let Y := Σ x, Fin (n x)
  let a (y : Y) := b y.1 y.2
  let L (y : Y) := order n y.1
  let row (y : Y) := b y.1
  let h (y : Y) := z y.1
  refine offers (k := 3) (b := b) (offer := fun x i => scan (z x) (order n x) (offer x i))
    (order n) (init.compute _ 4) ?_
  refine (iterate (a := a) (b := row) (h := h) (k := 2) L
    (fun y r j => PlaneCut.best r (offer y.1 y.2 j)) ?_).before ?_
  · let get (t : Σ y : Y, (H × ℝ) × Fin (n y.1)) :
        Σ x, Fin (n x) × Fin (n x) := ⟨t.1.1,t.1.2,t.2.2⟩
    let input (t : Σ y : Y, (H × ℝ) × Fin (n y.1)) :=
      (a t.1,t.2.1,row t.1 t.2.2)
    have i := Circuit.refl input
    have sub := (body.pull get).before (i.fst.pair i.snd.snd)
    have j := Circuit.refl (fun t => (input t,offer t.1.1 t.1.2 t.2.2))
    exact sub.after (j.fst.snd.fst.best j.snd)
  · exact (Circuit.refl a).pair ((Circuit.unit a).trans (init.pull (fun y : Y => y.1)))

end Lumii.Driver
