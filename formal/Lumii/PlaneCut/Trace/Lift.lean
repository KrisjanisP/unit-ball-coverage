import Lumii.PlaneCut.Trace.Stage
import Lumii.PlaneCut.Trace.Wired
import Lumii.PlaneCut.Trace.Pivot

/-!
Enumerate the strict signs of a sum of separated terms. Removing one
term gives a threshold for its query coordinate. All comparisons between
thresholds have one fewer term, even though their slots are now pairs.
This is a fixed-depth elimination by pivots. It does not need a rank or
general-position assumption on the input coefficients.
-/

namespace Lumii.PlaneCut.Trace
noncomputable section
open scoped Classical

variable {K Q : Type}

private theorem split_sign (a x r : ℝ) :
    ((a = 0 ∧ 0 < r) ∨ (0 < a ∧ (-1 / a)*r < x) ∨ (a < 0 ∧ (1/a)*r < -x)) ↔
      0 < a*x + r := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · simp only [ha.ne, not_lt.mpr ha.le, ha, false_and, false_or, true_and]
    rw [div_mul_eq_mul_div, div_lt_iff_of_neg ha]
    constructor <;> intro h <;> linarith
  · simp [ha]
  · simp only [ha.ne', not_lt.mpr ha.le, ha, false_and, false_or, true_and, or_false]
    rw [div_mul_eq_mul_div, div_lt_iff₀ ha]
    constructor <;> intro h <;> linarith

/-- Eliminate a separated sum by its ordered list of coefficients. -/
def liftSign (m : Mode) (Q : Type) (n : ℕ) :
    ∀ (K : Type) [Channels K] (L : List (Wired m K Q)), L.length = n →
      Patterns (fun k q => 0 < eval (erase L) k q) m := by
  induction n with
  | zero =>
    intro K _ L hl
    have h := List.length_eq_zero_iff.mp hl
    subst L
    exact (Patterns.slot (Q := Q) (K := K) (m := m) (.bit false)).copy
      (by simp [Atom.gate,Gate.holds,Gate.read,erase,eval_nil])
  | succ n ih =>
    intro K _ L hl
    cases L with
    | nil => simp at hl
    | cons t L =>
      have he : L.length = n := by simpa using hl
      let cut (c : Calc m K) (x : Q → ℝ) :
          Patterns (fun k q => c.val k * eval (erase L) k q < x q) m :=
        Patterns.cut (fun k q => c.val k * eval (erase L) k q) x
          ((ih (K × K) (delta L c) (by rw [delta_length,he])).copy
            (by intro p q; rw [delta_eval, sub_pos]))
      let flat := (Patterns.slot (.sign .zero t.1)).both (ih K L he)
      let pos := (Patterns.slot (.sign .pos t.1)).both (cut (.div (.lit .negOne) t.1) t.2)
      let neg := (Patterns.slot (.sign .neg t.1)).both
        (cut (.div (.lit .one) t.1) fun q => -t.2 q)
      exact (flat.either (pos.either neg)).copy (by
        intro k q
        rw [erase_cons,eval_cons]
        simp only [Atom.gate,Gate.holds,Gate.read,Sign.test,decide_eq_true_eq,Calc.val_div,
          show ∀ a : Literal, ∀ k : K, (Calc.lit (m := m) a).val k = a.val from fun _ _ => rfl,
          Literal.val]
        exact split_sign _ _ _)

private abbrev externalChannels (K : Type) : Channels K := ⟨fun _ _ => 0⟩

/-- The general theorem allows arbitrary slot coefficient functions, so no
coordinate reads are needed and the channel map can be everywhere zero. -/
def separated (L : List (Term K Q)) :
    @Patterns K Q (externalChannels K) (fun k q => 0 < eval L k q) .external :=
  letI : Channels K := externalChannels K
  (liftSign .external Q (externalize L).length K (externalize L) rfl).copy
    (by intro k q; rw [erase_externalize])

/-- Geometry uses only direct coefficient circuits. Query coefficients
can be arbitrary: the generated code never evaluates them. -/
def base (K Q : Type) [Channels K] : Stage K Q where
  Has f := {L : List (Wired .direct K Q) // eval (erase L) = f}
  slot a := ⟨[(a, fun _ => 1)], by funext k q; simp [erase,eval]⟩
  param a := ⟨[(.lit .one, a)], by funext k q; simp [erase,eval,Calc.val,Literal.val]⟩
  add a b := ⟨a.val ++ b.val, by rw [erase_append,eval_append, a.property, b.property]⟩
  mul a b := ⟨weave a.val b.val, by rw [weave_eval, a.property, b.property]⟩
  pos a := (liftSign .direct Q a.val.length K a.val rfl).copy (by intro k q; rw [a.property])

variable [Channels K] {a b : Scalar K Q}

def Value.lt (ha : Value a) (hb : Value b) : Patterns (fun k q => a k q < b k q) :=
  let A := ha (base K Q)
  let B := hb A.next
  B.next.lt (B.lift A.value) B.value

def Value.le (ha : Value a) (hb : Value b) : Patterns (fun k q => a k q ≤ b k q) :=
  (hb.lt ha).neg.copy fun _ _ => not_lt

def Value.eq (ha : Value a) (hb : Value b) : Patterns (fun k q => a k q = b k q) :=
  ((ha.le hb).both (hb.le ha)).copy fun _ _ => le_antisymm_iff.symm

end
end Lumii.PlaneCut.Trace
