import Lumii.PlaneCut.Ram.Unroll.Words
import Lumii.PlaneCut.Ram.Generator.Scalar
import Lumii.PlaneCut.Ram.Generator.Table

/-!
Unroll direct recipes into ordered lists of symbolic tests. A pivot squares
the current list of slots, then fixes the odd channels of each resulting
test. No real data are read while constructing the tests.
-/

namespace Lumii.PlaneCut.Ram.Unroll
open Trace

variable {n : ℕ} {K : Type} [Channels K]

def Site.channels (k : Site n) (i : ℕ) : Expr n :=
  if i = 0 then k.x else if i = 1 then k.y else k.r

def Coords (v : Fin n → ℝ) (s : ℕ → Expr n) (k : K) : Prop :=
  ∀ i, (s i).val v = Channels.get i k

theorem Site.coords (k : Site n) (v : Fin n → ℝ) : Coords v k.channels (k.val v) := by
  intro i
  rw [channels, Generator.read_key]
  split_ifs <;> rfl

def interleave (s t : ℕ → Expr n) (i : ℕ) : Expr n :=
  if i % 2 = 0 then s (i / 2) else t (i / 2)

theorem Coords.pair {v : Fin n → ℝ} {s t : ℕ → Expr n} {k l : K}
    (hs : Coords v s k) (ht : Coords v t l) : Coords v (interleave s t) (k,l) := by
  intro i
  rw [interleave, Generator.read_pair]
  split
  · exact hs _
  · exact ht _

private def scalar : {K : Type} → [Channels K] → Calc .direct K → (ℕ → Expr n) → Expr n
  | _, _, @Calc.given _ _ _ bad _, _ => nomatch bad
  | _, _, @Calc.lit _ _ _ .zero, _ => .zero
  | _, _, @Calc.lit _ _ _ .one, _ => .one
  | _, _, @Calc.lit _ _ _ .negOne, _ => .sub .zero .one
  | _, _, @Calc.lit _ _ _ .two, _ => .add .one .one
  | _, _, .coord i, s => s i.val
  | _, _, .radius, s => s 2
  | _, _, @Calc.left _ _ _ e, s => scalar e fun i => s (2*i)
  | _, _, @Calc.right _ _ _ e, s => scalar e fun i => s (2*i+1)
  | _, _, @Calc.mul _ _ _ a b, s => .mul (scalar a s) (scalar b s)
  | _, _, @Calc.sub _ _ _ a b, s => .sub (scalar a s) (scalar b s)
  | _, _, @Calc.div _ _ _ a b, s => .div (scalar a s) (scalar b s)

private theorem scalar_correct (e : Calc .direct K) {v : Fin n → ℝ} {s : ℕ → Expr n}
    {k : K} (h : Coords v s k) : (scalar e s).val v = e.val k := by
  induction e generalizing s with
  | given bad _ => cases bad
  | lit t => cases t <;> norm_num [scalar, Expr.val, Calc.val, Literal.val]
  | coord i => fin_cases i; exact h 0; exact h 1
  | radius => exact h 2
  | left e ih =>
    rw [scalar, Calc.val]
    apply ih
    intro i
    simpa only [Generator.read_pair, show 2*i%2 = 0 by omega, ite_true,
      show 2*i/2 = i by omega] using h (2*i)
  | right e ih =>
    rw [scalar, Calc.val]
    apply ih
    intro i
    simpa only [Generator.read_pair, show ¬ (2*i+1)%2 = 0 by omega, ite_false,
      show (2*i+1)/2 = i by omega] using h (2*i+1)
  | mul _ _ ih jh | sub _ _ ih jh => rw [scalar, Expr.val, ih h, jh h, Calc.val]
  | div _ _ ih jh => rw [scalar, Expr.val, ih h, jh h, Calc.val_div]

def basic (a : Atom .direct K) (s : ℕ → Expr n) : Expr n :=
  match a with
  | .bit b => if b then .one else .zero
  | .sign .zero e => eqE (scalar e s) .zero
  | .sign .pos e => .strict .zero (scalar e s)
  | .sign .neg e => .strict (scalar e s) .zero

theorem basic_correct (a : Atom .direct K) {v : Fin n → ℝ} (s : ℕ → Expr n)
    (k : K) (h : Coords v s k) : (basic a s).yes v ↔ a.gate.read k = true := by
  cases a with
  | bit b => cases b <;> simp [basic, Expr.yes, Expr.val, Atom.gate, Gate.read]
  | sign t e =>
    cases t <;> simp [basic, scalar_correct e h, Expr.val, Atom.gate, Gate.read, Sign.test]

def combine (j : Join) (a b : Expr n) : Expr n :=
  match j with
  | .both => a.both b
  | .either => a.either b

/-- Preserve the order and multiplicities of `Recipe.build`, even for empty
slot lists and for the leading false gate of every pivot. -/
def gates : {K : Type} → [Channels K] → (a : Recipe .direct K) → (L : List (ℕ → Expr n)) →
    List ((ℕ → Expr n) → Expr n)
  | _, _, @Recipe.one _ _ _ a, _ => [basic a]
  | _, _, @Recipe.wild _ _ _, _ => [fun _ => .one, fun _ => .zero]
  | _, _, @Recipe.neg _ _ _ a, L => (gates a L).map fun g s => notE (g s)
  | _, _, @Recipe.pair _ _ _ j a b, L =>
    (gates a L ×ˢ gates b L).map fun p s => combine j (p.1 s) (p.2 s)
  | _, _, @Recipe.pivot _ _ _ a, L =>
    let pairs := (L ×ˢ L).map fun p => interleave p.1 p.2
    (fun _ => .zero) :: (L ×ˢ gates a pairs).map fun p s => notE (p.2 (interleave s p.1))

private theorem alignedProduct {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop}
    {A : List α} {B : List β} {C : List γ} {D : List δ}
    (h : List.Forall₂ R A B) (k : List.Forall₂ S C D) :
    List.Forall₂ (fun p q => R p.1 q.1 ∧ S p.2 q.2) (A ×ˢ C) (B ×ˢ D) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.product_cons, List.product_cons]
    refine List.rel_append (List.rel_map ?_ k) ih
    intro _ _ hs
    exact ⟨h, hs⟩

theorem gates_correct (a : Recipe .direct K) {v : Fin n → ℝ}
    {L : List (ℕ → Expr n)} {Y : List K} (h : List.Forall₂ (Coords v) L Y) :
    List.Forall₂ (fun g t => ∀ s k, Coords v s k → ((g s).yes v ↔ t.read k = true))
      (gates a L) (a.build Y) := by
  induction a generalizing L with
  | one t => exact .cons (basic_correct t) .nil
  | wild =>
    refine .cons ?_ (.cons ?_ .nil) <;> intro s k _ <;> simp [Expr.yes, Expr.val, Gate.read]
  | neg a ih =>
    rw [gates, Recipe.build]
    refine List.rel_map ?_ (ih h)
    intro g t hg s k hk
    simp [hg s k hk, Gate.read]
  | pair j a b ia ib =>
    rw [gates, Recipe.build]
    refine List.rel_map ?_ (alignedProduct (ia h) (ib h))
    intro p q hp s k hk
    cases j <;> simp [combine, hp.1 s k hk, hp.2 s k hk, Gate.read, Join.bit]
  | pivot a ih =>
    have hs : List.Forall₂ (Coords v)
        ((L ×ˢ L).map fun p => interleave p.1 p.2) (Y ×ˢ Y) := by
      rw [List.forall₂_map_left_iff]
      exact (alignedProduct h h).imp fun _ _ hp => hp.1.pair hp.2
    rw [gates, Recipe.build]
    refine .cons ?_ (List.rel_map ?_ (alignedProduct h (ih hs)))
    · intro s k _
      simp [Expr.yes, Expr.val, Gate.read]
    · intro p q hp s k hk
      simp [hp.2 _ _ (hk.pair hp.1), Gate.read]

end Lumii.PlaneCut.Ram.Unroll
