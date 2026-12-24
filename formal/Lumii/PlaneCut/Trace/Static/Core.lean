import Lumii.PlaneCut.Trace.Pivot

/-! Computable direct recipes with their polynomial output bounds. -/

namespace Lumii.PlaneCut.Trace.Static

/-- The recipe and bound data of a direct pattern list, without its test or proofs. -/
structure Code (K : Type) [Channels K] where
  recipe : Recipe .direct K
  A : ℕ
  h : ℕ

variable {K Q : Type} [Channels K] {P R : Test K Q}

def pack (D : Patterns P) : Code K := ⟨D.recipe, D.A, D.h⟩

namespace Code

def slot (a : Atom .direct K) : Code K := ⟨.one a, 1, 0⟩

def wild : Code K := ⟨.wild, 2, 0⟩

def neg (d : Code K) : Code K := ⟨.neg d.recipe, d.A, d.h⟩

def both (d e : Code K) : Code K :=
  ⟨.pair .both d.recipe e.recipe, d.A * e.A, d.h + e.h⟩

def either (d e : Code K) : Code K :=
  ⟨.pair .either d.recipe e.recipe, d.A * e.A, d.h + e.h⟩

def pivot (d : Code (K × K)) : Code K :=
  ⟨.pivot d.recipe, 1 + d.A, 2 * d.h + 1⟩

end Code

@[simp] theorem pack_copy (D : Patterns P) (h : ∀ k q, P k q ↔ R k q) :
    pack (D.copy h) = pack D := rfl

@[simp] theorem pack_slot (a : Atom .direct K) :
    pack (Patterns.slot (Q := Q) a) = Code.slot a := rfl

@[simp] theorem pack_param (p : Q → Prop) :
    pack (Patterns.param (K := K) p) = Code.wild := rfl

@[simp] theorem pack_neg (D : Patterns P) :
    pack D.neg = (pack D).neg := rfl

@[simp] theorem pack_both (D : Patterns P) (E : Patterns R) :
    pack (D.both E) = (pack D).both (pack E) := rfl

@[simp] theorem pack_either (D : Patterns P) (E : Patterns R) :
    pack (D.either E) = (pack D).either (pack E) := rfl

@[simp] theorem pack_cut (T : Scalar K Q) (x : Q → ℝ)
    (D : Patterns (fun (p : K × K) (q : Q) => T p.2 q < T p.1 q)) :
    pack (Patterns.cut T x D) = (pack D).pivot := rfl

/-- A code agrees with the recipe and bounds of a pattern list. -/
def Represents (d : Code K) (D : Patterns P) : Prop := d = pack D

theorem Represents.copy {d : Code K} {D : Patterns P}
    (hd : Represents d D) (h : ∀ k q, P k q ↔ R k q) :
    Represents d (D.copy h) := by
  simpa only [Represents, pack_copy] using hd

theorem Represents.both {d e : Code K} {D : Patterns P} {E : Patterns R}
    (hd : Represents d D) (he : Represents e E) :
    Represents (d.both e) (D.both E) := by
  rw [Represents, pack_both, show d = pack D from hd, show e = pack E from he]

theorem Represents.neg {d : Code K} {D : Patterns P} (hd : Represents d D) :
    Represents d.neg D.neg := by
  rw [Represents, pack_neg, show d = pack D from hd]

theorem Represents.either {d e : Code K} {D : Patterns P} {E : Patterns R}
    (hd : Represents d D) (he : Represents e E) :
    Represents (d.either e) (D.either E) := by
  rw [Represents, pack_either, show d = pack D from hd, show e = pack E from he]

theorem Represents.pivot (T : Scalar K Q) (x : Q → ℝ) {d : Code (K × K)}
    {D : Patterns (fun (p : K × K) (q : Q) => T p.2 q < T p.1 q)}
    (hd : Represents d D) : Represents d.pivot (Patterns.cut T x D) := by
  rw [Represents, pack_cut, show d = pack D from hd]

theorem rep_slot (a : Atom .direct K) :
    Represents (Code.slot a) (Patterns.slot (Q := Q) a) := rfl

theorem rep_param (p : Q → Prop) :
    Represents Code.wild (Patterns.param (K := K) p) := rfl

end Lumii.PlaneCut.Trace.Static
