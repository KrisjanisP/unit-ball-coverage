import Lumii.Driver.Vectors

/-! Closed ball tests and their restrictions to boundary spheres. -/

open Lumii.Reduction

namespace Lumii.Driver.Circuit

variable {A X : Type} [Pack A] {a : X → A} {d : ℕ}
  {p q z : X → Vec d} {r t : X → ℝ} {s : X → Bool}

theorem two (a : X → A) : Circuit a (fun _ => (2 : ℝ)) :=
  ((one a).add (one a)).congr fun _ => by norm_num

theorem isFalse (hs : Circuit a s) : Test a (fun x => s x = false) :=
  hs.isTrue.not.congr fun x => by cases s x <;> simp

theorem atSphere (hq : Circuit a q) (ht : Circuit a t) (hz : Circuit a z) :
    Circuit a (fun x => Lumii.Reduction.atSphere (q x) (t x) (z x)) :=
  hq.vadd (ht.smul hz)

theorem ballNormal (hq : Circuit a q) (ht : Circuit a t) (hp : Circuit a p) (hs : Circuit a s) :
    Circuit a (fun x => Lumii.Reduction.ballNormal (q x) (t x) (p x) (s x)) := by
  have hv := ((two a).mul ht).smul (hp.vsub hq)
  exact hs.isTrue.cond hv hv.vneg

theorem ballThreshold (hq : Circuit a q) (ht : Circuit a t) (hp : Circuit a p)
    (hr : Circuit a r) (hs : Circuit a s) :
    Circuit a (fun x => Lumii.Reduction.ballThreshold (q x) (t x) (p x) (r x) (s x)) := by
  have hb := ((hp.vsub hq).norm.sq.add ht.sq).sub hr.sq
  exact hs.isTrue.cond hb hb.neg

theorem ballHit (hp : Circuit a p) (hr : Circuit a r) (hs : Circuit a s) (hz : Circuit a z) :
    Test a (fun x => Lumii.Reduction.ballHit (p x) (r x) (s x) (z x)) := by
  have hd := hz.dist hp
  exact ((hs.isTrue.and (hd.le hr)).or (hs.isFalse.and (hr.le hd))).congr fun x => by
    cases s x <;> simp [Lumii.Reduction.ballHit]

end Lumii.Driver.Circuit
