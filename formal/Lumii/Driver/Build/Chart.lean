import Lumii.Driver.Build.Ball
import Lumii.Driver.Chart

/-! Explicit stereographic chart maps, spherical cap tests and planar rows. -/

open Lumii.PlaneCut Lumii.SphereChart

namespace Lumii.Driver.Build.Net

variable {A X : Type} [Pack A] {a : X → A}

def north (A : Type) [Pack A] : Net A Space :=
  vec ![zero A, zero A, one A]

def plane (x y : Net A ℝ) : Net A Plane :=
  vec ![x, y]

def lift (z : Net A Plane) : Net A Space :=
  let x := z.coord 0
  let y := z.coord 1
  let r := x.sq.add y.sq
  let d := (one A).add r
  vec ![((two A).mul x).div d, ((two A).mul y).div d, (r.sub (one A)).div d]

def circleCenter (u : Net A Space) (b : Net A ℝ) : Net A Plane :=
  let d := (u.coord 2).sub b
  vec ![(u.coord 0).neg.div d, (u.coord 1).neg.div d]

def radiusSq (u : Net A Space) (b : Net A ℝ) : Net A ℝ :=
  (u.norm.sq.sub b.sq).div ((u.coord 2).sub b).sq

def regular (u : Net A Space) (b : Net A ℝ) : Guard A :=
  b.abs.lt u.norm

def singleton (u : Net A Space) (b : Net A ℝ) : Guard A :=
  u.nonzero.and (b.eq u.norm)

def row (z : Net A Plane) (r w v : Net A ℝ) : Net A Input.Row :=
  ⟨![z.code 0, z.code 1, r.get, w.get, v.get]⟩

namespace Rep

variable {U : Net A Space} {B : Net A ℝ} {Z : Net A Plane}
  {u : X → Space} {b : X → ℝ} {z : X → Plane}

theorem north (a : X → A) : (Net.north A).Rep a (fun _ => SphereChart.north) := by
  apply vec
  intro i
  fin_cases i
  · exact zero a
  · exact zero a
  · exact one a

theorem plane {u v : Net A ℝ} {x y : X → ℝ} (hx : u.Rep a x) (hy : v.Rep a y) :
    (u.plane v).Rep a (fun t => (WithLp.toLp 2 ![x t, y t] : Plane)) := by
  apply vec
  intro i
  fin_cases i
  · exact hx
  · exact hy

theorem lift (hz : Z.Rep a z) : Z.lift.Rep a (fun x => SphereChart.lift (z x)) := by
  have hx := hz.coord 0
  have hy := hz.coord 1
  have hr := hx.sq.add hy.sq
  have hd := (one a).add hr
  apply vec
  intro i
  fin_cases i
  · exact ((two a).mul hx).div hd
  · exact ((two a).mul hy).div hd
  · exact (hr.sub (one a)).div hd

theorem circleCenter (hu : U.Rep a u) (hb : B.Rep a b) :
    (U.circleCenter B).Rep a (fun x => SphereChart.circleCenter (u x) (b x)) := by
  have hd := (hu.coord 2).sub hb
  apply vec
  intro i
  fin_cases i
  · exact (hu.coord 0).neg.div hd
  · exact (hu.coord 1).neg.div hd

theorem radiusSq (hu : U.Rep a u) (hb : B.Rep a b) :
    (U.radiusSq B).Rep a (fun x => SphereChart.radiusSq (u x) (b x)) :=
  (hu.norm.sq.sub hb.sq).div ((hu.coord 2).sub hb).sq

theorem regular (hu : U.Rep a u) (hb : B.Rep a b) :
    (U.regular B).Rep a (fun x => |b x| < ‖u x‖) :=
  hb.abs.lt hu.norm

theorem singleton (hu : U.Rep a u) (hb : B.Rep a b) :
    (U.singleton B).Rep a (fun x => u x ≠ 0 ∧ b x = ‖u x‖) :=
  hu.nonzero.and (hb.eq hu.norm)

theorem row {R W V : Net A ℝ} {r w v : X → ℝ}
    (hz : Z.Rep a z) (hr : R.Rep a r) (hw : W.Rep a w) (hv : V.Rep a v) :
    (Z.row R W V).Rep a (fun x => (⟨(z x,r x),w x,v x⟩ : Input.Row)) := by
  intro j
  change Fin 5 at j
  fin_cases j
  · exact hz (0 : Fin 2)
  · exact hz (1 : Fin 2)
  · exact scalar.mp hr
  · exact scalar.mp hw
  · exact scalar.mp hv

end Rep
end Lumii.Driver.Build.Net
