import Lumii.ScoreBound.Approximation

/-!
An interior pattern chooses neither endpoint on any axis. Every pattern
contains the first positive and last negative label on each axis.
Removing these universal labels distinguishes the two weight domains
in the critical approximation bound.
-/

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

variable {D m : ℕ}

def interior (D m : ℕ) : Finset (Choice D m) :=
  Finset.univ.filter fun b => ∀ j, 0 < (b j).val ∧ (b j).val + 1 < m

def adjacent (b c : Choice D m) : Prop :=
  ∃ j, (∀ k, k ≠ j → b k = c k) ∧
    ((b j).val + 1 = (c j).val ∨ (c j).val + 1 = (b j).val)

def universal (D m : ℕ) : Finset (Label D m) :=
  Finset.univ.filter fun i => if i.2.2 then i.2.1.val = 0 else i.2.1.val + 1 = m

def clip (w : Label D m → ℝ) (i : Label D m) : ℝ :=
  if i ∈ universal D m then 0 else w i

def adjusted (f : Score (Label D m)) (w : Label D m → ℝ) : ℝ :=
  f (clip w) + prize (universal D m) w

theorem universal_subset (b : Choice D m) : universal D m ⊆ pattern b := by
  rintro ⟨j,k,s⟩ h
  cases s <;> simp only [universal,pattern,chosen,Finset.mem_filter,
    Finset.mem_univ,true_and,Bool.false_eq_true,↓reduceIte,Fin.le_def] at h ⊢ <;> omega

theorem clip_prize (b : Choice D m) (w : Label D m → ℝ) :
    prize (pattern b) (clip w) + prize (universal D m) w = prize (pattern b) w := by
  have he : ∑ i ∈ pattern b, (if i ∈ universal D m then w i else 0) =
      prize (universal D m) w := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (universal_subset b)]
    rfl
  rw [← he,prize,prize,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold clip; split <;> simp

end
end Lumii.ScoreBound
