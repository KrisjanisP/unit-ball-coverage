import Mathlib

/-!
Count scores when the output is the maximum of a fixed list. We need
only the parallelogram identity, which holds for all real affine forms.
The test inputs have two possible positive weights, 1 and 2.
-/

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

variable {I X : Type}

abbrev Score (I : Type) := (I → ℝ) → ℝ

def Preserves (f : Score I) : Prop :=
  ∀ a b c d : I → ℝ, a + b = c + d → f a + f b = f c + f d

theorem affine (f : (I → ℝ) →ₗ[ℝ] ℝ) (t : ℝ) : Preserves (fun w => f w + t) := by
  intro a b c d h
  have he := congrArg f h
  rw [map_add,map_add] at he
  linarith

def prize (S : Finset I) (w : I → ℝ) : ℝ := ∑ i ∈ S, w i

def binary (w : I → ℝ) : Prop := ∀ i, w i = 1 ∨ w i = 2

/-- Every evaluated score is bounded by the optimum, and some score attains it.
The particular scoring functions are fixed before assigning the weights. -/
def Exact (range : X → Finset I) (F : Finset (Score I)) : Prop :=
  ∀ w : I → ℝ, binary w → ∃ x,
    (∀ y, prize (range y) w ≤ prize (range x) w) ∧
    (∀ f ∈ F, f w ≤ prize (range x) w) ∧
    ∃ f ∈ F, f w = prize (range x) w

variable [Fintype I] [MetricSpace X]

def captured (p : I → X) (x : X) : Finset I :=
  Finset.univ.filter fun i => dist x (p i) ≤ 1

@[simp] theorem mem_captured (p : I → X) (x : X) (i : I) :
    i ∈ captured p x ↔ dist x (p i) ≤ 1 := by simp [captured]

end
end Lumii.ScoreBound
