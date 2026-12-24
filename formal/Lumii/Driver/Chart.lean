import Lumii.Driver.Ball

/-! Circuit closures for stereographic chart maps and spherical cap tests. -/

open Lumii.SphereChart

namespace Lumii.Driver.Circuit

variable {A X : Type} [Pack A] {a : X → A} {u : X → Space} {b : X → ℝ} {z : X → Plane}

theorem north (a : X → A) : Circuit a (fun _ => SphereChart.north) := by
  apply vec.mpr
  intro i
  fin_cases i
  · exact zero a
  · exact zero a
  · exact one a

theorem plane {x y : X → ℝ} (hx : Circuit a x) (hy : Circuit a y) :
    Circuit a (fun t => (WithLp.toLp 2 ![x t, y t] : Plane)) := by
  apply vec.mpr
  intro i
  fin_cases i
  · exact hx
  · exact hy

theorem lift (hz : Circuit a z) : Circuit a (fun x => SphereChart.lift (z x)) := by
  have hx := hz.coord 0
  have hy := hz.coord 1
  have hr := hx.sq.add hy.sq
  have hd := (one a).add hr
  apply vec.mpr
  intro i
  fin_cases i
  · exact ((two a).mul hx).div hd
  · exact ((two a).mul hy).div hd
  · exact (hr.sub (one a)).div hd

theorem circleCenter (hu : Circuit a u) (hb : Circuit a b) :
    Circuit a (fun x => SphereChart.circleCenter (u x) (b x)) := by
  have hd := (hu.coord 2).sub hb
  apply vec.mpr
  intro i
  fin_cases i
  · exact (hu.coord 0).neg.div hd
  · exact (hu.coord 1).neg.div hd

theorem radiusSq (hu : Circuit a u) (hb : Circuit a b) :
    Circuit a (fun x => SphereChart.radiusSq (u x) (b x)) :=
  (hu.norm.sq.sub hb.sq).div ((hu.coord 2).sub hb).sq

theorem regular (hu : Circuit a u) (hb : Circuit a b) :
    Test a (fun x => |b x| < ‖u x‖) :=
  hb.abs.lt hu.norm

theorem singleton (hu : Circuit a u) (hb : Circuit a b) :
    Test a (fun x => u x ≠ 0 ∧ b x = ‖u x‖) :=
  hu.nonzero.and (hb.eq hu.norm)

end Lumii.Driver.Circuit
