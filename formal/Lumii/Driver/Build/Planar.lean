import Lumii.Driver.Build.Passes
import Lumii.Driver.Planar

/-! Compile a chart call, preserving the caller's tape and adding its full-row weights. -/

open Lumii.PlaneCut Lumii.PlaneCut.Ram Lumii.Reduction Lumii.SphereChart
open scoped Classical

namespace Lumii.Driver.Build

variable {X B H : Type} [Pack B] [Pack H]

def Guard.weight (p : Guard B) (v : Net B ℝ) : Net B ℝ :=
  p.cond v (Net.zero B)

theorem Guard.Rep.weight {p : Guard B} {v : Net B ℝ} {a : X → B} {w : X → ℝ} {P : X → Prop}
    (ht : p.Rep a P) (hw : v.Rep a w) :
    (p.weight v).Rep a (fun x => if P x then w x else 0) :=
  ht.cond hw (Net.Rep.zero a)

private def unpackNet (put : Net Plane H) : Net (ℝ × Plane × ℝ) (H × ℝ) :=
  let j := Net.refl (ℝ × Plane × ℝ)
  (j.snd.fst.trans put).pair (j.fst.add j.snd.snd)

private theorem unpack {u : Net Plane H} (off : X → ℝ) (read : X → Plane × ℝ)
    (put : X → Plane → H) (hput : u.Rep (fun t : X × Plane => t.2) (fun t => put t.1 t.2)) :
    (unpackNet u).Rep (fun x => (off x,read x))
      (fun x => (put x (read x).1,off x + (read x).2)) := by
  have j := Net.Rep.refl (fun x => (off x,read x))
  exact (j.snd.fst.trans (hput.pull (fun x => (x,(read x).1)))).pair (j.fst.add j.snd.snd)

def planarCode (M : Scan.Machine) (row : Net B Input.Row) (off : Net B ℝ)
    (put : Net Plane H) : Cmd Unit (H × ℝ) :=
  let i := (Net.refl (Unit × B)).snd
  let raw := (restoreCode Input.Row (Plane × ℝ) (Driver.call M)).onTape (i.trans row)
  let delta := (i.trans off).total
  (delta.pair raw).seq (unpackNet put).compute

variable {I : X → Type} [∀ x, Fintype (I x)] {b : (x : X) → I x → B}

theorem planar {row : Net B Input.Row} {off : Net B ℝ} {put : Net Plane H}
    (L : (x : X) → List (I x)) (hL : Enumerates L)
    (C : (x : X) → Chart (I x) H) (w : (x : X) → I x → ℝ) (hw : ∀ x i, 0 ≤ w x i)
    (hrow : row.Rep (fun t : Σ x, I x => b t.1 t.2)
      (fun t => chartRow (C t.1) (w t.1) t.2))
    (hoff : off.Rep (fun t : Σ x, I x => b t.1 t.2)
      (fun t => select (C t.1).full (w t.1) t.2))
    (hput : put.Rep (fun t : X × Plane => t.2) (fun t => (C t.1).put t.2)) :
    (planarCode Fast.solver row off put).Rep 2 (blank X) (tape L b)
      (fun x => (C x).result (w x)) := by
  let c x := chartRow (C x) (w x)
  have hr := Driver.invoke_spec (fun x => (C x).center) (fun x => (C x).sq)
    (fun x => select (C x).inside (w x)) (fun x => select (C x).outside (w x))
    (fun x => (C x).pos) (fun x => (C x).nonneg (hw x)) (tape L c)
    (fun x => (hL x).map (c x))
  let read x := (C x).read (w x)
  have i := (Net.Rep.refl (fun t : Σ x, I x => ((),b t.1 t.2))).snd
  have raw := Build.onTape (b := b) (c := c) (h := read) L (by decide)
    (Build.restore L (by decide) hr) (i.trans hrow)
  have delta := Build.total (a := blank X) (b := b) L hL
    (fun x => select (C x).full (w x)) (i.trans hoff)
  have out := unpack (fun x => sumAt (C x).full (w x)) read (fun x => (C x).put) hput
  exact ((delta.weaken (j := 2) (by decide)).pair raw).seq (out.compute _ 2)

end Lumii.Driver.Build
