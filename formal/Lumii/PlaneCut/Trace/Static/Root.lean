import Lumii.PlaneCut.Trace.Static.Stage
import Lumii.PlaneCut.Trace.Root

/-! Compile a square root by branching on the radicand before adjoining the root. -/

namespace Lumii.PlaneCut.Trace.Static

variable {K Q : Type} [Channels K] {a : Scalar K Q}

namespace Layer

def radical (S : Layer K) (w : S.E) : Layer K where
  E := S.E × S.E
  slot f := (S.slot f, S.slot (.lit .zero))
  param := (S.param, S.slot (.lit .zero))
  add x y := (S.add x.1 y.1, S.add x.2 y.2)
  mul x y := (S.add (S.mul x.1 y.1) (S.mul (S.mul x.2 y.2) w),
    S.add (S.mul x.1 y.2) (S.mul x.2 y.1))
  pos x := ((S.pos x.1).both
      ((S.lt x.2 (S.slot (.lit .zero))).neg.either
        (S.lt (S.mul (S.mul x.2 x.2) w) (S.mul x.1 x.1)))).either
      ((S.pos x.2).both
        (S.lt (S.mul x.1 x.1) (S.mul (S.mul x.2 x.2) w)))

def Rep.radical {S : Layer K} {T : Stage K Q} (r : S.Rep T) {w : S.E} {hw : T.Has a}
    (hx : r.rel w hw) (hn : ∀ k q, 0 ≤ a k q) :
    (S.radical w).Rep (T.radical a hw hn) where
  rel := fun {f} x (h : T.Radical a f) => r.rel x.1 h.hA ∧ r.rel x.2 h.hB
  slot f := ⟨r.slot f, r.slot (.lit .zero)⟩
  param f := ⟨r.param f, r.slot (.lit .zero)⟩
  add hy hz := ⟨r.add hy.1 hz.1, r.add hy.2 hz.2⟩
  mul hy hz := ⟨r.add (r.mul hy.1 hz.1) (r.mul (r.mul hy.2 hz.2) hx),
    r.add (r.mul hy.1 hz.2) (r.mul hy.2 hz.1)⟩
  pos hy := ((r.pos hy.1).both
      ((r.lt hy.2 (r.slot (.lit .zero))).neg.either
        (r.lt (r.mul (r.mul hy.2 hy.2) hx) (r.mul hy.1 hy.1)))).either
      ((r.pos hy.2).both
        (r.lt (r.mul hy.1 hy.1) (r.mul (r.mul hy.2 hy.2) hx)))

end Layer

namespace Term

def sqrt (t : Term K) : Term K := fun S =>
  let T := t S
  let U := T.next.branch (T.next.pos T.value)
  let w : U.E := (T.value, T.next.slot (.lit .zero))
  ⟨U.radical w, fun x => ((T.lift x, T.lift x), U.slot (.lit .zero)),
    (U.slot (.lit .zero), U.slot (.lit .one))⟩

theorem Rep.sqrt {t : Term K} {v : Value a} (ht : t.Rep v) : t.sqrt.Rep v.sqrt := by
  intro S T r
  obtain ⟨r₁, lift₁, h₁⟩ := ht r
  let r₂ := r₁.branch (r₁.pos h₁)
  refine ⟨r₂.radical ?_ ?_, ?_, ?_⟩
  · exact ⟨h₁, r₁.slot (.lit .zero)⟩
  · intro k q
    split
    · exact le_of_lt (by assumption)
    · exact le_refl 0
  · exact fun hx => ⟨⟨lift₁ hx, lift₁ hx⟩, r₂.slot (.lit .zero)⟩
  · exact ⟨r₂.slot (.lit .zero), r₂.slot (.lit .one)⟩

end Term
end Lumii.PlaneCut.Trace.Static
