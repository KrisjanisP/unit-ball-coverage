import Lumii.Driver.Build.Vectors

/-! Explicit closed ball tests and their restrictions to boundary spheres. -/

open Lumii.Reduction

namespace Lumii.Driver.Build.Net

variable {A X : Type} [Pack A] {a : X → A} {d : ℕ}

def two (A : Type) [Pack A] : Net A ℝ :=
  (one A).add (one A)

def isFalse (s : Net A Bool) : Guard A :=
  s.isTrue.not

def atSphere (q : Net A (Vec d)) (t : Net A ℝ) (z : Net A (Vec d)) : Net A (Vec d) :=
  q.vadd (t.smul z)

def ballNormal (q : Net A (Vec d)) (t : Net A ℝ) (p : Net A (Vec d)) (s : Net A Bool) :
    Net A (Vec d) :=
  let v := ((two A).mul t).smul (p.vsub q)
  s.isTrue.cond v v.vneg

def ballThreshold (q : Net A (Vec d)) (t : Net A ℝ) (p : Net A (Vec d)) (r : Net A ℝ)
    (s : Net A Bool) : Net A ℝ :=
  let b := ((p.vsub q).norm.sq.add t.sq).sub r.sq
  s.isTrue.cond b b.neg

def ballHit (p : Net A (Vec d)) (r : Net A ℝ) (s : Net A Bool) (z : Net A (Vec d)) : Guard A :=
  let d := z.dist p
  (s.isTrue.and (d.le r)).or (s.isFalse.and (r.le d))

namespace Rep

variable {P Q Z : Net A (Vec d)} {R T : Net A ℝ} {S : Net A Bool}
  {p q z : X → Vec d} {r t : X → ℝ} {s : X → Bool}

theorem two (a : X → A) : (Net.two A).Rep a (fun _ => (2 : ℝ)) :=
  ((one a).add (one a)).congr fun _ => by norm_num

theorem isFalse (hs : S.Rep a s) : S.isFalse.Rep a (fun x => s x = false) :=
  hs.isTrue.not.congr fun x => by cases s x <;> simp

theorem atSphere (hq : Q.Rep a q) (ht : T.Rep a t) (hz : Z.Rep a z) :
    (Q.atSphere T Z).Rep a (fun x => Lumii.Reduction.atSphere (q x) (t x) (z x)) :=
  hq.vadd (ht.smul hz)

theorem ballNormal (hq : Q.Rep a q) (ht : T.Rep a t) (hp : P.Rep a p) (hs : S.Rep a s) :
    (Q.ballNormal T P S).Rep a (fun x => Lumii.Reduction.ballNormal (q x) (t x) (p x) (s x)) := by
  have hv := ((two a).mul ht).smul (hp.vsub hq)
  exact hs.isTrue.cond hv hv.vneg

theorem ballThreshold (hq : Q.Rep a q) (ht : T.Rep a t) (hp : P.Rep a p)
    (hr : R.Rep a r) (hs : S.Rep a s) :
    (Q.ballThreshold T P R S).Rep a
      (fun x => Lumii.Reduction.ballThreshold (q x) (t x) (p x) (r x) (s x)) := by
  have hb := ((hp.vsub hq).norm.sq.add ht.sq).sub hr.sq
  exact hs.isTrue.cond hb hb.neg

theorem ballHit (hp : P.Rep a p) (hr : R.Rep a r) (hs : S.Rep a s) (hz : Z.Rep a z) :
    (P.ballHit R S Z).Rep a (fun x => Lumii.Reduction.ballHit (p x) (r x) (s x) (z x)) := by
  have hd := hz.dist hp
  exact ((hs.isTrue.and (hd.le hr)).or (hs.isFalse.and (hr.le hd))).congr fun x => by
    cases s x <;> simp [Lumii.Reduction.ballHit]

end Rep
end Lumii.Driver.Build.Net
