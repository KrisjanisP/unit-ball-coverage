import Lumii.ScoreBound.Factor

/-!
Approximation by a fixed maximum of scores on the unpadded grid.
The ball radius remains one. Every score is bounded by an attainable
prize and their maximum approximates the prize at every centre.
-/

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

variable {D m : ℕ}

def Achieves (domain : (Label D m → ℝ) → Prop) (a : ℝ)
    (F : Finset (Score (Label D m))) : Prop :=
  ∀ w, domain w →
    (∀ f ∈ F, ∃ x : Point D, f w ≤ prize (captured site x) w) ∧
    ∀ x : Point D, ∃ f ∈ F, a * prize (captured site x) w ≤ f w

/-- This cube includes zero. The exact lower bound in `Binary` uses 1 and 2. -/
def bits {I : Type} (w : I → ℝ) := ∀ i, w i = 0 ∨ w i = 1

theorem bits_nonneg {I : Type} {w : I → ℝ} (h : bits w) (i : I) : 0 ≤ w i := by
  rcases h i with hi|hi <;> simp [hi]

/-- Give both sites of the selected pair on each axis unit weight. -/
def demand (b : Choice D m) (i : Label D m) : ℝ :=
  if i.2.1 = b i.1 then 1 else 0

theorem bits_demand (b : Choice D m) : bits (demand b) := by
  intro i
  unfold demand
  split <;> simp

def agreements (b c : Choice D m) : ℕ :=
  (Finset.univ.filter fun j => b j = c j).card

theorem prize_le_pattern (hD : 0 < D) (hm : 0 < m)
    {w : Label D m → ℝ} (hw : ∀ i, 0 ≤ w i) (x : Point D) :
    ∃ c : Choice D m, prize (captured site x) w ≤ prize (pattern c) w := by
  obtain ⟨c, hc⟩ := extends_grid hD hm x
  exact ⟨c, Finset.sum_le_sum_of_subset_of_nonneg hc (fun i _ _ => hw i)⟩

end
end Lumii.ScoreBound
