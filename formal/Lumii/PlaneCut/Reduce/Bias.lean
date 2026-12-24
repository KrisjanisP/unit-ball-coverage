import Mathlib

/-! Conditional failure probability for the signed discrepancy on one
trace. Each remaining mixed pair contributes one independent sign. -/

namespace Lumii.PlaneCut.Reduce
noncomputable section
open scoped Classical

variable {K : Type*}

/-- Equality with the discrepancy allowance is a success. -/
def fail (l : ℕ) (d : ℝ) : ℝ := if (l : ℝ)^3 < d^4 then 1 else 0

def bad (l : ℕ) : ℕ → ℝ → ℝ
  | 0, d => fail l d
  | m+1, d => (bad l m (d+1) + bad l m (d-1)) / 2

def pascal (l m : ℕ) (d : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (m+1),
    (m.choose i : ℝ) * fail l (d + 2 * (i : ℝ) - m)) / 2^m

def mark (U : Set K) (x : K) : ℝ := if x ∈ U then 1 else 0

def swing (p : K × K) (U : Set K) : ℝ := mark U p.1 - mark U p.2

def mixed (L : List (K × K)) (U : Set K) : ℕ :=
  (L.filter fun p => decide (swing p U ≠ 0)).length

def hits (L : List K) (U : Set K) : ℝ := (L.map (mark U)).sum

def slots (L : List (K × K)) : List K := L.flatMap fun p => [p.1, p.2]

def freq (L : List K) (U : Set K) : ℝ := hits L U / L.length

theorem slots_length (L : List (K × K)) : (slots L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [slots, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

end
end Lumii.PlaneCut.Reduce
