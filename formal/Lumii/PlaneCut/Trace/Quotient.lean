import Lumii.PlaneCut.Trace.Stage

/-! Positive-denominator representations, including Lean's total inverse at zero. -/

namespace Lumii.PlaneCut.Trace
noncomputable section
open scoped Classical
variable {K Q : Type} [Channels K] {a b : Scalar K Q}

namespace Stage

structure Fraction (S : Stage K Q) (f : Scalar K Q) where
  num : Scalar K Q
  den : Scalar K Q
  hnum : S.Has num
  hden : S.Has den
  positive : ∀ k q, 0 < den k q
  eq : ∀ k q, f k q = num k q / den k q

def fractionLift (S : Stage K Q) {f} (h : S.Has f) : S.Fraction f :=
  ⟨f, fun _ _ => 1, h, S.slot (.lit .one), fun _ _ => zero_lt_one,
    fun _ _ => by simp⟩

def fraction (S : Stage K Q) : Stage K Q where
  Has := S.Fraction
  slot f := S.fractionLift (S.slot f)
  param f := S.fractionLift (S.param f)
  add x y := ⟨_, _, S.add (S.mul x.hnum y.hden) (S.mul y.hnum x.hden),
    S.mul x.hden y.hden, fun k q => mul_pos (x.positive k q) (y.positive k q), by
      intro k q
      rw [x.eq, y.eq]
      field_simp [ne_of_gt (x.positive k q), ne_of_gt (y.positive k q)]
      ⟩
  mul x y := ⟨_, _, S.mul x.hnum y.hnum, S.mul x.hden y.hden,
    fun k q => mul_pos (x.positive k q) (y.positive k q), by
      intro k q
      rw [x.eq, y.eq]
      ring⟩
  pos x := (S.pos x.hnum).copy (by
    intro k q
    rw [x.eq]
    exact (div_pos_iff_of_pos_right (x.positive k q)).symm)

end Stage

def Value.inv (ha : Value a) : Value (fun k q => (a k q)⁻¹) := fun S =>
  let A := ha S
  let T := A.next
  let P : Test K Q := fun k q => 0 < a k q * a k q
  let D := T.pos (T.mul A.value A.value)
  let U := T.branch D
  let den : Scalar K Q := fun k q => if P k q then a k q * a k q else 1
  let hden : U.Has den := ⟨_, _, T.mul A.value A.value, T.slot (.lit .one), fun _ _ => rfl⟩
  ⟨U.fraction, fun h => U.fractionLift (T.inject P (A.lift h)),
    ⟨a, den, T.inject P A.value, hden, (by
      intro k q
      by_cases h : P k q
      · simpa only [den, ite_eq_left h] using h
      · simp [den, h]), (by
      intro k q
      by_cases h : a k q = 0
      · simp [den, P, h]
      · have hp : P k q := mul_self_pos.mpr h
        simp only [den, ite_eq_left hp]
        field_simp)⟩⟩

def Value.div (ha : Value a) (hb : Value b) : Value (fun k q => a k q / b k q) :=
  (ha.mul hb.inv).copy fun _ _ => (div_eq_mul_inv _ _).symm

end
end Lumii.PlaneCut.Trace
