import Lumii.PlaneCut.Trace.Patterns

/-!
A stage represents scalar expressions closed under ring operations,
and supplies a polynomial mask list for the strict sign of each one.
Extending a stage keeps the old representations available. This lets
two independently built expressions use a common stage at comparison time.
-/

namespace Lumii.PlaneCut.Trace
noncomputable section
open scoped Classical

structure Stage (K Q : Type) [Channels K] where
  Has : Scalar K Q → Type 1
  slot : ∀ (a : Calc .direct K), Has (fun k _ => a.val k)
  param : ∀ (a : Q → ℝ), Has (fun _ q => a q)
  add : ∀ {a b}, Has a → Has b → Has (fun k q => a k q + b k q)
  mul : ∀ {a b}, Has a → Has b → Has (fun k q => a k q * b k q)
  pos : ∀ {a}, Has a → Patterns (fun k q => 0 < a k q)

variable {K Q : Type} [Channels K] {a b : Scalar K Q}

/-- Change only the represented function, leaving the stage data intact. -/
def Stage.copy (S : Stage K Q) (ha : S.Has a) (h : ∀ k q, a k q = b k q) : S.Has b :=
  (show a = b from funext fun k => funext (h k)) ▸ ha

def Stage.sub (S : Stage K Q) (ha : S.Has a) (hb : S.Has b) :
    S.Has (fun k q => a k q - b k q) :=
  S.copy (S.add ha (S.mul (S.slot (.lit .negOne)) hb)) fun _ _ => by
    simp only [Calc.val, Literal.val, neg_one_mul, sub_eq_add_neg]

def Stage.lt (S : Stage K Q) (ha : S.Has a) (hb : S.Has b) :
    Patterns (fun k q => a k q < b k q) :=
  (S.pos (S.sub hb ha)).copy fun _ _ => sub_pos

structure Extension (S : Stage K Q) (a : Scalar K Q) where
  next : Stage K Q
  lift : ∀ {f}, S.Has f → next.Has f
  value : next.Has a

def Value (a : Scalar K Q) := ∀ S : Stage K Q, Extension S a

def Value.slot (f : Calc .direct K) : Value (Q := Q) (fun k _ => f.val k) :=
  fun S => ⟨S, fun v => v, S.slot f⟩

def Value.param (f : Q → ℝ) : Value (K := K) (fun _ q => f q) :=
  fun S => ⟨S, fun v => v, S.param f⟩

/-- Arbitrary constants are query parameters; use `Value.slot` for a circuit literal. -/
def Value.const (x : ℝ) : Value (K := K) (Q := Q) (fun _ _ => x) := Value.param (fun _ => x)

def Value.add (ha : Value a) (hb : Value b) : Value (fun k q => a k q + b k q) := fun S =>
  let A := ha S
  let B := hb A.next
  ⟨B.next, fun f => B.lift (A.lift f), B.next.add (B.lift A.value) B.value⟩

def Value.sub (ha : Value a) (hb : Value b) : Value (fun k q => a k q - b k q) := fun S =>
  let A := ha S
  let B := hb A.next
  ⟨B.next, fun f => B.lift (A.lift f), B.next.sub (B.lift A.value) B.value⟩

def Value.mul (ha : Value a) (hb : Value b) : Value (fun k q => a k q * b k q) := fun S =>
  let A := ha S
  let B := hb A.next
  ⟨B.next, fun f => B.lift (A.lift f), B.next.mul (B.lift A.value) B.value⟩

def Value.copy (ha : Value a) (h : ∀ k q, a k q = b k q) : Value b :=
  (show a = b from funext fun k => funext (h k)) ▸ ha

def Value.sq (ha : Value a) : Value (fun k q => a k q ^ 2) :=
  (ha.mul ha).copy fun _ _ => (pow_two _).symm

def Value.neg (ha : Value a) : Value (fun k q => -a k q) :=
  ((Value.slot (.lit .negOne)).mul ha).copy fun _ _ => neg_one_mul _

namespace Stage

structure Branch (S : Stage K Q) (P : Test K Q) (f : Scalar K Q) where
  yes : Scalar K Q
  no : Scalar K Q
  hyes : S.Has yes
  hno : S.Has no
  eq : ∀ k q, f k q = if P k q then yes k q else no k q

def inject (S : Stage K Q) (P : Test K Q) {f} (h : S.Has f) : S.Branch P f :=
  ⟨f, f, h, h, fun _ _ => by simp⟩

def branch (S : Stage K Q) {P : Test K Q} (D : Patterns P) : Stage K Q where
  Has := S.Branch P
  slot f := S.inject P (S.slot f)
  param f := S.inject P (S.param f)
  add x y := ⟨_, _, S.add x.hyes y.hyes, S.add x.hno y.hno, by
    intro k q; rw [x.eq, y.eq]; split <;> rfl⟩
  mul x y := ⟨_, _, S.mul x.hyes y.hyes, S.mul x.hno y.hno, by
    intro k q; rw [x.eq, y.eq]; split <;> rfl⟩
  pos x := ((D.both (S.pos x.hyes)).either (D.neg.both (S.pos x.hno))).copy (by
    intro k q; rw [x.eq]; by_cases h : P k q <;> simp [h])

end Stage

def Value.branch {P : Test K Q} (D : Patterns P) (ha : Value a) (hb : Value b) :
    Value (fun k q => if P k q then a k q else b k q) := fun S =>
  let A := ha S
  let B := hb A.next
  ⟨B.next.branch D, fun f => B.next.inject P (B.lift (A.lift f)),
    (⟨a, b, B.lift A.value, B.value, fun _ _ => rfl⟩ : B.next.Branch P _)⟩

end
end Lumii.PlaneCut.Trace
