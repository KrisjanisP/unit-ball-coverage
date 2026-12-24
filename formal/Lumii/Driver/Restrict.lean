import Lumii.Driver.Vectors

/-! Fixed-width circuits for restriction to a rim, including tangencies. -/

open Lumii.Reduction

namespace Lumii.Driver.Circuit

variable {X A : Type} [Pack A] {a : X → A} {d : ℕ} {u v : X → Vec (d + 1)}
  {b t : X → ℝ} {z : X → Vec d}

private theorem prepend (hb : Circuit a b) (hz : Circuit a z) :
    Circuit a (fun x => (WithLp.toLp 2 (Fin.cons (b x) (z x).ofLp) : Vec (d + 1))) := by
  apply vec.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact hb
  | succ j => exact hz.coord j

private theorem tail (hu : Circuit a u) :
    Circuit a (fun x => (WithLp.toLp 2 (Fin.tail (u x).ofLp) : Vec d)) :=
  vec.mpr fun i => hu.coord i.succ

private theorem scale (hu : Circuit a u) (hb : Circuit a b) :
    Circuit a (fun x => Real.sqrt (1 - (b x / ‖u x‖) ^ 2)) :=
  ((one a).sub (hb.div hu.norm).sq).sqrt

theorem rim (hu : Circuit a u) (hb : Circuit a b) (hz : Circuit a z) :
    Circuit a (fun x => Lumii.Reduction.rim (u x) (b x) (z x)) :=
  ((axis a d).vsub hu.tip).reflect ((hb.div hu.norm).prepend ((hu.scale hb).smul hz))

theorem down (hu : Circuit a u) (hb : Circuit a b) (hv : Circuit a v) :
    Circuit a (fun x => Lumii.Reduction.down (u x) (b x) (v x)) :=
  (hu.scale hb).smul (((axis a d).vsub hu.tip).reflectSymm hv).tail

theorem shiftBound (hu : Circuit a u) (hb : Circuit a b) (hv : Circuit a v) (ht : Circuit a t) :
    Circuit a (fun x => Lumii.Reduction.shiftBound (u x) (b x) (v x) (t x)) :=
  ht.sub ((hb.div hu.norm).mul (hv.inner hu.tip))

theorem eligible (hu : Circuit a u) (hb : Circuit a b) :
    Test a (fun x => Lumii.Reduction.eligible (u x) (b x)) :=
  hu.nonzero.and (hb.abs.le hu.norm)

end Lumii.Driver.Circuit
