import Lumii.PlaneCut.Trace.Static.Stage
import Lumii.PlaneCut.Trace.Quotient

/-! Compile division using fractions with positive denominator, including inverse at zero. -/

namespace Lumii.PlaneCut.Trace.Static

variable {K Q : Type} [Channels K] {a b : Scalar K Q}

namespace Layer

def fraction (S : Layer K) : Layer K where
  E := S.E × S.E
  slot f := (S.slot f, S.slot (.lit .one))
  param := (S.param, S.slot (.lit .one))
  add x y := (S.add (S.mul x.1 y.2) (S.mul y.1 x.2), S.mul x.2 y.2)
  mul x y := (S.mul x.1 y.1, S.mul x.2 y.2)
  pos x := S.pos x.1

def Rep.fraction {S : Layer K} {T : Stage K Q} (r : S.Rep T) :
    S.fraction.Rep T.fraction where
  rel := fun {f} x (h : T.Fraction f) => r.rel x.1 h.hnum ∧ r.rel x.2 h.hden
  slot f := ⟨r.slot f, r.slot (.lit .one)⟩
  param f := ⟨r.param f, r.slot (.lit .one)⟩
  add hx hy := ⟨r.add (r.mul hx.1 hy.2) (r.mul hy.1 hx.2), r.mul hx.2 hy.2⟩
  mul hx hy := ⟨r.mul hx.1 hy.1, r.mul hx.2 hy.2⟩
  pos hx := r.pos hx.1

end Layer

namespace Term

def inv (t : Term K) : Term K := fun S =>
  let A := t S
  let T := A.next
  let square := T.mul A.value A.value
  let U := T.branch (T.pos square)
  ⟨U.fraction, fun x => ((A.lift x, A.lift x), U.slot (.lit .one)),
    ((A.value, A.value), (square, T.slot (.lit .one)))⟩

def div (t u : Term K) : Term K := t.mul u.inv

variable {t u : Term K} {v : Value a} {w : Value b}

theorem Rep.inv (ht : t.Rep v) : t.inv.Rep v.inv := by
  intro S T r
  obtain ⟨r₁, lift₁, h₁⟩ := ht r
  have hs := r₁.mul h₁ h₁
  let r₂ := r₁.branch (r₁.pos hs)
  exact ⟨r₂.fraction, fun hx => ⟨⟨lift₁ hx, lift₁ hx⟩, r₂.slot (.lit .one)⟩,
    ⟨⟨h₁, h₁⟩, ⟨hs, r₁.slot (.lit .one)⟩⟩⟩

theorem Rep.div (ht : t.Rep v) (hu : u.Rep w) : (t.div u).Rep (v.div w) :=
  Rep.copy (ht.mul hu.inv) fun _ _ => (div_eq_mul_inv _ _).symm

end Term
end Lumii.PlaneCut.Trace.Static
