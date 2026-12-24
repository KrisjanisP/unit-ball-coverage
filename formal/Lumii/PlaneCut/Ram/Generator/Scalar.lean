import Lumii.PlaneCut.Ram.Generator.Env
import Lumii.PlaneCut.Trace.Circuit

/-!
No real constant is supplied by the compiler's host. Every literal
has a closed expression from zero and one. A compound slot is a pair
of readable slots; a projection therefore needs no runtime search.
-/

namespace Lumii.PlaneCut.Ram.Generator
noncomputable section
open Input Rewrite Pad Masks Trace

variable {D E : Env} {K : Type} [Channels K]

theorem read_key (i : ℕ) (k : Key) :
    Channels.get i k = if i = 0 then k.1 0 else if i = 1 then k.1 1 else k.2 := rfl

theorem read_pair (i : ℕ) (p : K × K) :
    Channels.get i p =
      if i%2 = 0 then Channels.get (i/2) p.1 else Channels.get (i/2) p.2 := rfl

def Slot (E : Env) (k : E.Dom → K) :=
  ∀ i, Scalar E (fun x => Channels.get i (k x))

theorem Slot.key {k : E.Dom → Key} (h : ∀ i, Scalar E (fun x => key3 (k x) i)) :
    Slot E k := by
  intro i
  by_cases h₀ : i = 0
  · subst i; exact h 0
  by_cases h₁ : i = 1
  · subst i; exact h 1
  simp only [read_key,h₀,h₁,ite_false]
  exact h 2

theorem Slot.pair {a b : E.Dom → K} (ha : Slot E a) (hb : Slot E b) :
    Slot E (fun x => (a x,b x)) := by
  intro i
  by_cases h : i%2 = 0
  · simpa only [read_pair,h,ite_true] using ha (i/2)
  · simpa only [read_pair,h,ite_false] using hb (i/2)

theorem Slot.fst {p : E.Dom → K × K} (h : Slot E p) : Slot E (fun x => (p x).1) := by
  intro i
  simpa only [read_pair,show 2*i%2 = 0 by omega,ite_true,show 2*i/2 = i by omega] using h (2*i)

theorem Slot.snd {p : E.Dom → K × K} (h : Slot E p) : Slot E (fun x => (p x).2) := by
  intro i
  simpa only [read_pair,show ¬ (2*i+1)%2 = 0 by omega,ite_false,
    show (2*i+1)/2 = i by omega] using h (2*i+1)

theorem Slot.reindex {k : E.Dom → K} {u : D.Dom → E.Dom} (hk : Slot E k) (hu : Map D E u) :
    Slot D (fun x => k (u x)) := fun i => (hk i).reindex hu

theorem newest (E : Env) : Slot (push E) (fun x => x.2) := by
  apply Slot.key
  intro i
  refine ⟨.load (Fin.natAdd E.n (Fin.rev i)),fun x => ?_⟩
  change Fin.append (E.read x.1) (backward x.2) (Fin.natAdd E.n (Fin.rev i)) = _
  rw [Fin.append_right]
  fin_cases i <;> rfl

theorem Slot.scalar (e : Calc .direct K) {k : E.Dom → K} (h : Slot E k) :
    Scalar E (fun x => e.val (k x)) := by
  induction e with
  | given bad _ => cases bad
  | lit a =>
    cases a with
    | zero => exact ⟨.zero,fun _ => rfl⟩
    | one => exact ⟨.one,fun _ => rfl⟩
    | negOne => exact ⟨.sub .zero .one,fun x => by simp [Expr.val,Calc.val,Literal.val]⟩
    | two => exact ⟨.add .one .one,fun x => by norm_num [Expr.val,Calc.val,Literal.val]⟩
  | coord i =>
    fin_cases i
    · exact h 0
    · exact h 1
  | radius => exact h 2
  | left e ih => exact ih h.fst
  | right e ih => exact ih h.snd
  | mul _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih h
    obtain ⟨b,hb⟩ := jh h
    exact ⟨a.mul b,fun x => by simp only [Expr.val,ha,hb,Calc.val]⟩
  | sub _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih h
    obtain ⟨b,hb⟩ := jh h
    exact ⟨a.sub b,fun x => by simp only [Expr.val,ha,hb,Calc.val]⟩
  | div _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih h
    obtain ⟨b,hb⟩ := jh h
    exact ⟨a.div b,fun x => by simp only [Expr.val,ha,hb,Calc.val_div]⟩

theorem Bit.const (E : Env) (b : Bool) : Bit E (fun _ => b) := by
  cases b
  · exact ⟨.zero,fun _ => rfl⟩
  · exact ⟨.one,fun _ => rfl⟩

theorem Bit.neg {f : E.Dom → Bool} (h : Bit E f) : Bit E (fun x => !(f x)) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨.sub .one a,fun x => ?_⟩
  simp only [Expr.val,ha]; cases f x <;> norm_num [flag]

theorem Bit.combine {f g : E.Dom → Bool} (j : Join) (hf : Bit E f) (hg : Bit E g) :
    Bit E (fun x => j.bit (f x) (g x)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨match j with | .both => a.both b | .either => a.either b,fun x => ?_⟩
  cases j <;> simp only [Expr.both,Expr.either,Expr.val,ha,hb] <;>
    cases f x <;> cases g x <;> norm_num [flag,Join.bit]

theorem Scalar.sign {f : E.Dom → ℝ} (s : Sign) (h : Scalar E f) :
    Bit E (fun x => s.test (f x)) := by
  obtain ⟨a,ha⟩ := h
  cases s with
  | zero =>
    refine ⟨.le a .zero (.le .zero a .one .zero) .zero,fun x => ?_⟩
    simp only [Expr.val,ha,flag,Sign.test,decide_eq_true_eq]
    split_ifs <;> first | rfl | exfalso; exact ‹¬ f x = 0› (le_antisymm ‹_› ‹_›) | linarith
  | pos =>
    refine ⟨.strict .zero a,fun x => ?_⟩
    simp only [Expr.strict,Expr.val,ha,flag,Sign.test,decide_eq_true_eq]
    split_ifs <;> first | rfl | linarith
  | neg =>
    refine ⟨.strict a .zero,fun x => ?_⟩
    simp only [Expr.strict,Expr.val,ha,flag,Sign.test,decide_eq_true_eq]
    split_ifs <;> first | rfl | linarith

def Readable (K : Type) [Channels K] (E : Env) (g : E.Dom → Gate .direct K) :=
  ∀ (D : Env) (u : D.Dom → E.Dom), Map D E u →
    ∀ (k : D.Dom → K), Slot D k → Bit D (fun x => (g (u x)).read (k x))

theorem atom (E : Env) (a : Atom .direct K) : Readable K E (fun _ => a.gate) := by
  intro D _ _ k hk
  cases a with
  | bit v => exact Bit.const D v
  | sign s e => exact Scalar.sign s (hk.scalar e)

theorem Readable.reindex {g : E.Dom → Gate .direct K} {u : D.Dom → E.Dom}
    (hg : Readable K E g) (hu : Map D E u) : Readable K D (fun x => g (u x)) :=
  fun B _ hv => hg B _ (hu.comp hv)

def testEnv (E : Env) : Env :=
  ⟨E.Dom × Key,E.n+3,fun x => Fin.append (E.read x.1) (key3 x.2)⟩

theorem Readable.tests {g : E.Dom → Gate .direct Key} (hg : Readable Key E g) :
    Tests E (fun x => (g x).read) := by
  have hm : Map (testEnv E) E (fun x => x.1) :=
    fun i => ⟨.load (Fin.castAdd 3 i), fun _ => Fin.append_left ..⟩
  have hk : Slot (testEnv E) (fun x => x.2) := .key fun i =>
    ⟨.load (Fin.natAdd E.n i),fun _ => Fin.append_right ..⟩
  obtain ⟨e,he⟩ := hg _ _ hm _ hk
  exact ⟨e,fun x k => he (x,k)⟩

end
end Lumii.PlaneCut.Ram.Generator
