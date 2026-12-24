import Lumii.Driver.Invoke
import Lumii.Driver.Passes

/-!
Use the same planar ROM for every chart. The outer computation supplies
one positive-radius row per label in its own enumeration order. The
returned plane point and score then pass through the chart.
-/

open Lumii.PlaneCut Lumii.Reduction Lumii.SphereChart

namespace Lumii.Driver
noncomputable section
open scoped Classical

variable {X B H : Type} [Pack B] [Pack H] {I : X → Type} [∀ x, Fintype (I x)]
  {b : (x : X) → I x → B}

theorem Test.weight {a : X → B} {w : X → ℝ} {P : X → Prop}
    (ht : Test a P) (hw : Circuit a w) :
    Circuit a (fun x => if P x then w x else 0) := ht.cond hw (Circuit.zero a)

def chartRow {ι : Type} {Y : Type} (C : Chart ι Y) (w : ι → ℝ) (i : ι) : Input.Row :=
  ⟨(C.center i,Real.sqrt (C.sq i)),select C.inside w i,select C.outside w i⟩

private theorem unpack (off : X → ℝ) (read : X → Plane × ℝ) (put : X → Plane → H)
    (hput : Circuit (fun t : X × Plane => t.2) (fun t => put t.1 t.2)) :
    Circuit (fun x => (off x,read x)) (fun x => (put x (read x).1,off x + (read x).2)) := by
  have j := Circuit.refl (fun x => (off x,read x))
  exact (j.snd.fst.trans (hput.pull (fun x => (x,(read x).1)))).pair (j.fst.add j.snd.snd)

theorem planar (L : (x : X) → List (I x)) (hL : Enumerates L)
    (C : (x : X) → Chart (I x) H) (w : (x : X) → I x → ℝ) (hw : ∀ x i, 0 ≤ w x i)
    (hrow : Circuit (fun t : Σ x, I x => b t.1 t.2)
      (fun t => chartRow (C t.1) (w t.1) t.2))
    (hoff : Circuit (fun t : Σ x, I x => b t.1 t.2)
      (fun t => select (C t.1).full (w t.1) t.2))
    (hput : Circuit (fun t : X × Plane => t.2) (fun t => (C t.1).put t.2)) :
    Computes 2 (blank X) (tape L b) (fun x => (C x).result (w x)) := by
  let c x := chartRow (C x) (w x)
  have hr := invoke (fun x => (C x).center) (fun x => (C x).sq)
    (fun x => select (C x).inside (w x)) (fun x => select (C x).outside (w x))
    (fun x => (C x).pos) (fun x => (C x).nonneg (hw x)) (tape L c)
    (fun x => (hL x).map (c x))
  have i := Circuit.refl (fun t : Σ x, I x => ((),b t.1 t.2))
  let read x := (C x).read (w x)
  have raw : Computes 2 (blank X) (tape L b) read :=
    Computes.onTape L (by decide) (restore L (by decide) hr) (i.snd.trans hrow)
  let off x := sumAt (C x).full (w x)
  have delta : Computes 1 (blank X) (tape L b) off :=
    total L hL (fun x => select (C x).full (w x)) (i.snd.trans hoff)
  have out := unpack off read (fun x => (C x).put) hput
  exact ((delta.weaken (j := 2) (by decide)).pair raw).seq (out.compute _ 2)

end
end Lumii.Driver
