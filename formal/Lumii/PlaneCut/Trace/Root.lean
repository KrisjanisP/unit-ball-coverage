import Lumii.PlaneCut.Trace.Stage
import Lumii.PlaneCut.Trace.Sign

/-! Adjoin a nonnegative square root and reduce all signs to the previous stage. -/

namespace Lumii.PlaneCut.Trace
noncomputable section
open scoped Classical
variable {K Q : Type} [Channels K] {a : Scalar K Q}

namespace Stage

structure Radical (S : Stage K Q) (w : Scalar K Q) (f : Scalar K Q) where
  A : Scalar K Q
  B : Scalar K Q
  hA : S.Has A
  hB : S.Has B
  eq : ∀ k q, f k q = A k q + B k q * Real.sqrt (w k q)

def radicalInject (S : Stage K Q) (w : Scalar K Q) {f} (h : S.Has f) :
    S.Radical w f :=
  ⟨f, fun _ _ => 0, h, S.slot (.lit .zero), by simp⟩

def radical (S : Stage K Q) (w : Scalar K Q) (hw : S.Has w)
    (hn : ∀ k q, 0 ≤ w k q) : Stage K Q where
  Has := S.Radical w
  slot f := S.radicalInject w (S.slot f)
  param f := S.radicalInject w (S.param f)
  add x y := ⟨_, _, S.add x.hA y.hA, S.add x.hB y.hB, by
    intro k q
    rw [x.eq, y.eq]
    ring⟩
  mul x y := ⟨_, _,
    S.add (S.mul x.hA y.hA) (S.mul (S.mul x.hB y.hB) hw),
    S.add (S.mul x.hA y.hB) (S.mul x.hB y.hA), by
    intro k q
    rw [x.eq, y.eq]
    calc
      _ = x.A k q * y.A k q + x.B k q * y.B k q * (Real.sqrt (w k q))^2 +
          (x.A k q * y.B k q + x.B k q * y.A k q) * Real.sqrt (w k q) := by ring
      _ = _ := by rw [Real.sq_sqrt (hn k q)]⟩
  pos x := ((S.pos x.hA).both
      ((S.lt x.hB (S.slot (.lit .zero))).neg.either
        (S.lt (S.mul (S.mul x.hB x.hB) hw) (S.mul x.hA x.hA)))).either
      ((S.pos x.hB).both
        (S.lt (S.mul x.hA x.hA) (S.mul (S.mul x.hB x.hB) hw))) |>.copy (by
          intro k q
          rw [x.eq]
          exact (root_pos_iff _ _ _ (hn k q)).symm)

end Stage

def Value.sqrt (ha : Value a) : Value (fun k q => Real.sqrt (a k q)) := fun S =>
  let T := ha S
  let D := T.next.pos T.value
  let U := T.next.branch D
  let w : Scalar K Q := fun k q => if 0 < a k q then a k q else 0
  let hw : U.Has w := ⟨a, fun _ _ => 0, T.value, T.next.slot (.lit .zero), fun _ _ => rfl⟩
  let hn : ∀ k q, 0 ≤ w k q := by
    intro k q
    dsimp [w]
    split
    · exact le_of_lt (by assumption)
    · exact le_refl 0
  ⟨U.radical w hw hn, fun f => U.radicalInject w (T.next.inject _ (T.lift f)),
    ⟨fun _ _ => 0, fun _ _ => 1, U.slot (.lit .zero), U.slot (.lit .one), by
      intro k q
      simp only [zero_add, one_mul]
      dsimp [w]
      by_cases h : 0 < a k q
      · simp [h]
      · simp [h, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h)]⟩⟩

end
end Lumii.PlaneCut.Trace
