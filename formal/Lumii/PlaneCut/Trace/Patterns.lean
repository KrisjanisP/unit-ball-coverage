import Lumii.PlaneCut.Trace.Recipe

/-!
Polynomial lists of masks. Each entry describes one bit per key, evaluated
only on the given list. The chosen entry for a query has to work on all
slots simultaneously. The other entries may be spurious.
-/

namespace Lumii.PlaneCut.Trace
noncomputable section
open scoped Classical

abbrev Test (K Q : Type) := K → Q → Prop
abbrev Scalar (K Q : Type) := K → Q → ℝ

/-- A list generator, a circuit recipe realizing it, a polynomial
output bound and a coverage proof. -/
structure Patterns {K Q : Type} [Channels K] (P : Test K Q) (m : Mode := .direct) where
  list : List K → List (K → Prop)
  recipe : Recipe m K
  realizes : ∀ L, recipe.list L = list L
  A : ℕ
  h : ℕ
  size : ∀ L, (list L).length ≤ A * (1 + L.length)^h
  covers : ∀ L (q : Q), ∃ U ∈ list L, ∀ k ∈ L, U k ↔ P k q

variable {K Q : Type} [Channels K] {P R : Test K Q} {m : Mode}

def Patterns.copy (D : Patterns P m) (h : ∀ k q, P k q ↔ R k q) : Patterns R m where
  list := D.list
  recipe := D.recipe
  realizes := D.realizes
  A := D.A
  h := D.h
  size := D.size
  covers L q := by
    obtain ⟨U, hu, he⟩ := D.covers L q
    exact ⟨U, hu, fun k hk => (he k hk).trans (h k q)⟩

def Patterns.slot (g : Atom m K) : Patterns (Q := Q) (fun k _ => g.gate.holds k) m where
  list _ := [g.gate.holds]
  recipe := .one g
  realizes _ := rfl
  A := 1
  h := 0
  size _ := by simp
  covers _ _ := ⟨g.gate.holds, by simp, fun _ _ => Iff.rfl⟩

def Patterns.param (p : Q → Prop) : Patterns (K := K) (fun _ q => p q) where
  list _ := [fun _ => True, fun _ => False]
  recipe := .wild
  realizes := Recipe.list_wild
  A := 2
  h := 0
  size _ := by simp
  covers L q := by
    by_cases h : p q
    · exact ⟨fun _ => True, by simp, fun _ _ => by simp [h]⟩
    · exact ⟨fun _ => False, by simp, fun _ _ => by simp [h]⟩

def Patterns.neg (D : Patterns P m) : Patterns (fun k q => ¬ P k q) m where
  list L := (D.list L).map (fun U k => ¬ U k)
  recipe := .neg D.recipe
  realizes L := by rw [Recipe.list_neg, D.realizes]
  A := D.A
  h := D.h
  size L := by simpa using D.size L
  covers L q := by
    obtain ⟨U, hu, he⟩ := D.covers L q
    exact ⟨_, List.mem_map_of_mem hu, fun k hk => not_congr (he k hk)⟩

def Patterns.combine (D : Patterns P m) (E : Patterns R m) (j : Join) :
    Patterns (fun k q => j.prop (P k q) (R k q)) m where
  list L := (D.list L ×ˢ E.list L).map (fun p k => j.prop (p.1 k) (p.2 k))
  recipe := .pair j D.recipe E.recipe
  realizes L := by rw [Recipe.list_pair,D.realizes,E.realizes]
  A := D.A * E.A
  h := D.h + E.h
  size L := by
    rw [List.length_map, List.length_product, pow_add, mul_mul_mul_comm]
    exact Nat.mul_le_mul (D.size L) (E.size L)
  covers L q := by
    obtain ⟨U, hu, he⟩ := D.covers L q
    obtain ⟨V, hv, hf⟩ := E.covers L q
    refine ⟨_, List.mem_map_of_mem (List.mem_product.mpr ⟨hu, hv⟩ : (U,V) ∈ _), ?_⟩
    intro k hk
    simp only [he k hk, hf k hk]

def Patterns.both (D : Patterns P m) (E : Patterns R m) : Patterns (fun k q => P k q ∧ R k q) m :=
  D.combine E .both

def Patterns.either (D : Patterns P m) (E : Patterns R m) : Patterns (fun k q => P k q ∨ R k q) m :=
  D.combine E .either

end
end Lumii.PlaneCut.Trace
