import Lumii.PlaneCut.Boundary

/-!
Circuits for one slot. Only the general separated-sum lemma uses
external coefficient functions. The geometric generators use `direct`:
the only input reads are the two coordinates and the squared radius.
Tests under a pivot are evaluated on a pair of earlier slots.
-/

namespace Lumii.PlaneCut.Trace
noncomputable section

inductive Mode where
  | direct
  | external

inductive Literal where
  | zero
  | one
  | negOne
  | two

def Literal.val : Literal → ℝ
  | .zero => 0
  | .one => 1
  | .negOne => -1
  | .two => 2

/-- The circuit index records how to read a slot's coordinates. Pair slots
interleave the channels of their two components. -/
class Channels (K : Type) where
  get : ℕ → K → ℝ

instance keyChannels : Channels Key where
  get i k := if i = 0 then k.1 0 else if i = 1 then k.1 1 else k.2

instance pairChannels {K : Type} [Channels K] : Channels (K × K) where
  get i k := if i % 2 = 0 then Channels.get (i / 2) k.1 else Channels.get (i / 2) k.2

inductive Calc (m : Mode) : (K : Type) → [Channels K] → Type 1 where
  | given {K} [Channels K] (h : m = .external) (f : K → ℝ) : Calc m K
  | lit {K} [Channels K] (a : Literal) : Calc m K
  | coord (i : Fin 2) : Calc m Key
  | radius : Calc m Key
  | left {K} [Channels K] (x : Calc m K) : Calc m (K × K)
  | right {K} [Channels K] (x : Calc m K) : Calc m (K × K)
  | mul {K} [Channels K] (x y : Calc m K) : Calc m K
  | sub {K} [Channels K] (x y : Calc m K) : Calc m K
  | div {K} [Channels K] (x y : Calc m K) : Calc m K

variable {K : Type} [Channels K] {m : Mode}

def Calc.val : {K : Type} → [Channels K] → Calc m K → K → ℝ
  | _, _, @Calc.given _ _ _ _ f, k => f k
  | _, _, @Calc.lit _ _ _ a, _ => a.val
  | _, _, .coord i, k => k.1 i
  | _, _, .radius, k => k.2
  | _, _, @Calc.left _ _ _ x, k => x.val k.1
  | _, _, @Calc.right _ _ _ x, k => x.val k.2
  | _, _, @Calc.mul _ _ _ x y, k => x.val k * y.val k
  | _, _, @Calc.sub _ _ _ x y, k => x.val k - y.val k
  | _, _, @Calc.div _ _ _ x y, k =>
    let b := y.val k
    if b = 0 then 0 else x.val k / b

theorem Calc.val_div (x y : Calc m K) (k : K) :
    (x.div y).val k = x.val k / y.val k := by
  rw [val]
  by_cases h : y.val k = 0 <;> simp [h]

/-- Structural charge for a scalar evaluation. A division pays for
testing the denominator and for the nonzero branch, even at zero. -/
def Calc.ticks : {K : Type} → [Channels K] → Calc m K → ℕ
  | _, _, @Calc.given .. | _, _, @Calc.lit .. | _, _, .coord .. | _, _, .radius => 1
  | _, _, @Calc.left _ _ _ x | _, _, @Calc.right _ _ _ x => x.ticks + 1
  | _, _, @Calc.mul _ _ _ x y | _, _, @Calc.sub _ _ _ x y => x.ticks + y.ticks + 1
  | _, _, @Calc.div _ _ _ x y => x.ticks + y.ticks + 2

inductive Sign where
  | zero
  | pos
  | neg

def Sign.test : Sign → ℝ → Bool
  | .zero, x => decide (x = 0)
  | .pos, x => decide (0 < x)
  | .neg, x => decide (x < 0)

inductive Join where
  | both
  | either

def Join.prop : Join → Prop → Prop → Prop
  | .both => And
  | .either => Or

def Join.bit : Join → Bool → Bool → Bool
  | .both => and
  | .either => or

inductive Gate (m : Mode) : (K : Type) → [Channels K] → Type 1 where
  | bit {K : Type} [Channels K] (v : Bool) : Gate m K
  | sign {K : Type} [Channels K] (s : Sign) (x : Calc m K) : Gate m K
  | neg {K : Type} [Channels K] (g : Gate m K) : Gate m K
  | combine {K : Type} [Channels K] (j : Join) (a b : Gate m K) : Gate m K
  | fix {K : Type} [Channels K] (y : K) (g : Gate m (K × K)) : Gate m K

/-- Static recipe leaves cannot fix a slot. Fixed slots are supplied by pivots. -/
inductive Atom (m : Mode) (K : Type) [Channels K] where
  | bit (v : Bool)
  | sign (s : Sign) (x : Calc m K)

def Atom.gate : Atom m K → Gate m K
  | .bit v => .bit v
  | .sign s x => .sign s x

def Gate.read : {K : Type} → [Channels K] → Gate m K → K → Bool
  | _, _, @Gate.bit _ _ _ v, _ => v
  | _, _, @Gate.sign _ _ _ s x, k => s.test (x.val k)
  | _, _, @Gate.neg _ _ _ g, k => !(g.read k)
  | _, _, @Gate.combine _ _ _ j a b, k => j.bit (a.read k) (b.read k)
  | _, _, @Gate.fix _ _ _ y g, k => !(g.read (k,y))

def Gate.ticks : {K : Type} → [Channels K] → Gate m K → ℕ
  | _, _, @Gate.bit _ _ _ _ => 1
  | _, _, @Gate.sign _ _ _ _ x => x.ticks + 1
  | _, _, @Gate.neg _ _ _ g => g.ticks + 1
  | _, _, @Gate.combine _ _ _ _ a b => a.ticks + b.ticks + 1
  | _, _, @Gate.fix _ _ _ _ g => g.ticks + 2

def Gate.holds (g : Gate m K) (k : K) := g.read k = true

theorem Gate.holds_neg (g : Gate m K) :
    g.neg.holds = fun k => ¬ g.holds k := by
  funext k
  simp [holds,read]

theorem Gate.holds_pair (j : Join) (a b : Gate m K) :
    (Gate.combine j a b).holds = fun k => j.prop (a.holds k) (b.holds k) := by
  funext k
  cases j <;> simp [holds, read, Join.bit, Join.prop]

theorem Gate.holds_fix (y : K) (g : Gate m (K × K)) :
    (Gate.fix y g).holds = fun k => ¬ g.holds (k,y) := by
  funext k
  simp [holds,read]

end
end Lumii.PlaneCut.Trace
