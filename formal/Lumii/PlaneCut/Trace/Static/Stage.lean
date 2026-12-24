import Lumii.PlaneCut.Trace.Static.Core
import Lumii.PlaneCut.Trace.Stage

/-!
Layers and terms build sign codes without query data. Their logical relations
track the corresponding stage expressions, including old expressions lifted
through each extension.
-/

namespace Lumii.PlaneCut.Trace.Static

structure Layer (K : Type) [Channels K] where
  E : Type 1
  slot : Calc .direct K → E
  param : E
  add : E → E → E
  mul : E → E → E
  pos : E → Code K

variable {K Q : Type} [Channels K] {a b : Scalar K Q}

namespace Layer

def sub (S : Layer K) (x y : S.E) : S.E :=
  S.add x (S.mul (S.slot (.lit .negOne)) y)

def lt (S : Layer K) (x y : S.E) : Code K := S.pos (S.sub y x)

structure Rep (S : Layer K) (T : Stage K Q) where
  rel : ∀ {a : Scalar K Q}, S.E → T.Has a → Prop
  slot : ∀ f, rel (S.slot f) (T.slot f)
  param : ∀ f, rel S.param (T.param f)
  add : ∀ {x y a b} {ha : T.Has a} {hb : T.Has b},
    rel x ha → rel y hb → rel (S.add x y) (T.add ha hb)
  mul : ∀ {x y a b} {ha : T.Has a} {hb : T.Has b},
    rel x ha → rel y hb → rel (S.mul x y) (T.mul ha hb)
  pos : ∀ {x a h}, rel (a := a) x h → Represents (S.pos x) (T.pos h)

variable {S : Layer K} {T : Stage K Q} {x y : S.E} {ha : T.Has a} {hb : T.Has b}

theorem Rep.copy (r : S.Rep T) (hx : r.rel x ha) (h : ∀ k q, a k q = b k q) :
    r.rel x (T.copy ha h) := by
  have e : a = b := funext fun k => funext (h k)
  subst b
  exact hx

theorem Rep.sub (r : S.Rep T) (hx : r.rel x ha) (hy : r.rel y hb) :
    r.rel (S.sub x y) (T.sub ha hb) := by
  unfold Stage.sub
  exact r.copy (r.add hx (r.mul (r.slot (.lit .negOne)) hy)) _

theorem Rep.lt (r : S.Rep T) (hx : r.rel x ha) (hy : r.rel y hb) :
    Represents (S.lt x y) (T.lt ha hb) :=
  r.pos (r.sub hy hx)

def branch (S : Layer K) (D : Code K) : Layer K where
  E := S.E × S.E
  slot f := (S.slot f, S.slot f)
  param := (S.param, S.param)
  add x y := (S.add x.1 y.1, S.add x.2 y.2)
  mul x y := (S.mul x.1 y.1, S.mul x.2 y.2)
  pos x := (D.both (S.pos x.1)).either (D.neg.both (S.pos x.2))

def Rep.branch (r : S.Rep T) {P : Test K Q} {D : Code K} {D' : Patterns P}
    (hD : Represents D D') : (S.branch D).Rep (T.branch D') where
  rel := fun {f} x (h : T.Branch P f) => r.rel x.1 h.hyes ∧ r.rel x.2 h.hno
  slot f := ⟨r.slot f, r.slot f⟩
  param f := ⟨r.param f, r.param f⟩
  add hx hy := ⟨r.add hx.1 hy.1, r.add hx.2 hy.2⟩
  mul hx hy := ⟨r.mul hx.1 hy.1, r.mul hx.2 hy.2⟩
  pos hx := (hD.both (r.pos hx.1)).either (hD.neg.both (r.pos hx.2))

end Layer

structure Growth (S : Layer K) where
  next : Layer K
  lift : S.E → next.E
  value : next.E

def Term (K : Type) [Channels K] := ∀ S : Layer K, Growth S

namespace Term

def Rep (t : Term K) (v : Value a) : Prop :=
  ∀ {S : Layer K} {T : Stage K Q} (r : S.Rep T),
    ∃ r' : (t S).next.Rep (v T).next,
      (∀ {x f h}, r.rel (a := f) x h → r'.rel ((t S).lift x) ((v T).lift h)) ∧
      r'.rel (t S).value (v T).value

def slot (f : Calc .direct K) : Term K := fun S => ⟨S, id, S.slot f⟩

def param : Term K := fun S => ⟨S, id, S.param⟩

def add (t u : Term K) : Term K := fun S =>
  let A := t S
  let B := u A.next
  ⟨B.next, fun x => B.lift (A.lift x), B.next.add (B.lift A.value) B.value⟩

def sub (t u : Term K) : Term K := fun S =>
  let A := t S
  let B := u A.next
  ⟨B.next, fun x => B.lift (A.lift x), B.next.sub (B.lift A.value) B.value⟩

def mul (t u : Term K) : Term K := fun S =>
  let A := t S
  let B := u A.next
  ⟨B.next, fun x => B.lift (A.lift x), B.next.mul (B.lift A.value) B.value⟩

def sq (t : Term K) : Term K := t.mul t

def neg (t : Term K) : Term K := (slot (.lit .negOne)).mul t

theorem rep_slot (f : Calc .direct K) : (slot f).Rep (Value.slot (Q := Q) f) :=
  fun r => ⟨r, fun hx => hx, r.slot f⟩

theorem rep_param (f : Q → ℝ) : (param (K := K)).Rep (Value.param f) :=
  fun r => ⟨r, fun hx => hx, r.param f⟩

variable {t u : Term K} {v : Value a} {w : Value b}

theorem Rep.copy (ht : t.Rep v) (h : ∀ k q, a k q = b k q) : t.Rep (v.copy h) := by
  have e : a = b := funext fun k => funext (h k)
  subst b
  intro S T r
  exact ht r

theorem Rep.add (ht : t.Rep v) (hu : u.Rep w) : (t.add u).Rep (v.add w) := by
  intro S T r
  obtain ⟨r₁, lift₁, h₁⟩ := ht r
  obtain ⟨r₂, lift₂, h₂⟩ := hu r₁
  exact ⟨r₂, fun hx => lift₂ (lift₁ hx), r₂.add (lift₂ h₁) h₂⟩

theorem Rep.sub (ht : t.Rep v) (hu : u.Rep w) : (t.sub u).Rep (v.sub w) := by
  intro S T r
  obtain ⟨r₁, lift₁, h₁⟩ := ht r
  obtain ⟨r₂, lift₂, h₂⟩ := hu r₁
  exact ⟨r₂, fun hx => lift₂ (lift₁ hx), r₂.sub (lift₂ h₁) h₂⟩

theorem Rep.mul (ht : t.Rep v) (hu : u.Rep w) : (t.mul u).Rep (v.mul w) := by
  intro S T r
  obtain ⟨r₁, lift₁, h₁⟩ := ht r
  obtain ⟨r₂, lift₂, h₂⟩ := hu r₁
  exact ⟨r₂, fun hx => lift₂ (lift₁ hx), r₂.mul (lift₂ h₁) h₂⟩

theorem Rep.sq (ht : t.Rep v) : t.sq.Rep v.sq :=
  Rep.copy (ht.mul ht) fun _ _ => (pow_two _).symm

theorem Rep.neg (ht : t.Rep v) : t.neg.Rep v.neg :=
  Rep.copy (Rep.mul (rep_slot (.lit .negOne)) ht) fun _ _ => neg_one_mul _

end Term
end Lumii.PlaneCut.Trace.Static
