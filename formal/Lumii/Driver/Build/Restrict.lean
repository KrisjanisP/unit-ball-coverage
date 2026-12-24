import Lumii.Driver.Build.Vectors
import Lumii.Driver.Restrict

/-! Explicit restriction to a rim, including tangencies. -/

open Lumii.Reduction

namespace Lumii.Driver.Build.Net

variable {A X : Type} [Pack A] {a : X → A} {d : ℕ}

private def prepend (b : Net A ℝ) (z : Net A (Vec d)) : Net A (Vec (d + 1)) :=
  vec (Fin.cons b z.coord)

private def tail (u : Net A (Vec (d + 1))) : Net A (Vec d) :=
  vec fun i => u.coord i.succ

private def scale (u : Net A (Vec (d + 1))) (b : Net A ℝ) : Net A ℝ :=
  ((one A).sub (b.div u.norm).sq).sqrt

def rim (u : Net A (Vec (d + 1))) (b : Net A ℝ) (z : Net A (Vec d)) :
    Net A (Vec (d + 1)) :=
  ((axis A d).vsub u.tip).reflect ((b.div u.norm).prepend ((u.scale b).smul z))

def down (u : Net A (Vec (d + 1))) (b : Net A ℝ) (v : Net A (Vec (d + 1))) :
    Net A (Vec d) :=
  (u.scale b).smul (((axis A d).vsub u.tip).reflectSymm v).tail

def shiftBound (u : Net A (Vec (d + 1))) (b : Net A ℝ) (v : Net A (Vec (d + 1)))
    (t : Net A ℝ) : Net A ℝ :=
  t.sub ((b.div u.norm).mul (v.inner u.tip))

def eligible (u : Net A (Vec (d + 1))) (b : Net A ℝ) : Guard A :=
  u.nonzero.and (b.abs.le u.norm)

namespace Rep

variable {U V : Net A (Vec (d + 1))} {B T : Net A ℝ} {Z : Net A (Vec d)}
  {u v : X → Vec (d + 1)} {b t : X → ℝ} {z : X → Vec d}

private theorem prepend (hb : B.Rep a b) (hz : Z.Rep a z) :
    (B.prepend Z).Rep a (fun x => (WithLp.toLp 2 (Fin.cons (b x) (z x).ofLp) : Vec (d + 1))) := by
  apply vec
  intro i
  cases i using Fin.cases with
  | zero => exact hb
  | succ j => exact hz.coord j

private theorem tail (hu : U.Rep a u) :
    U.tail.Rep a (fun x => (WithLp.toLp 2 (Fin.tail (u x).ofLp) : Vec d)) :=
  vec fun i => hu.coord i.succ

private theorem scale (hu : U.Rep a u) (hb : B.Rep a b) :
    (U.scale B).Rep a (fun x => Real.sqrt (1 - (b x / ‖u x‖) ^ 2)) :=
  ((one a).sub (hb.div hu.norm).sq).sqrt

theorem rim (hu : U.Rep a u) (hb : B.Rep a b) (hz : Z.Rep a z) :
    (U.rim B Z).Rep a (fun x => Lumii.Reduction.rim (u x) (b x) (z x)) :=
  ((axis a d).vsub hu.tip).reflect ((hb.div hu.norm).prepend ((hu.scale hb).smul hz))

theorem down (hu : U.Rep a u) (hb : B.Rep a b) (hv : V.Rep a v) :
    (U.down B V).Rep a (fun x => Lumii.Reduction.down (u x) (b x) (v x)) :=
  (hu.scale hb).smul (((axis a d).vsub hu.tip).reflectSymm hv).tail

theorem shiftBound (hu : U.Rep a u) (hb : B.Rep a b) (hv : V.Rep a v) (ht : T.Rep a t) :
    (U.shiftBound B V T).Rep a (fun x => Lumii.Reduction.shiftBound (u x) (b x) (v x) (t x)) :=
  ht.sub ((hb.div hu.norm).mul (hv.inner hu.tip))

theorem eligible (hu : U.Rep a u) (hb : B.Rep a b) :
    (U.eligible B).Rep a (fun x => Lumii.Reduction.eligible (u x) (b x)) :=
  hu.nonzero.and (hb.abs.le hu.norm)

end Rep
end Lumii.Driver.Build.Net
