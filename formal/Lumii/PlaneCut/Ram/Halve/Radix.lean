import Lumii.PlaneCut.Ram.Pad
import Lumii.PlaneCut.Reduce.Table

/-!
For one mask, store the pending differences in {-1,0,1} as a finite
base-four fraction, with digits 0,1,2. Multiplication and two comparisons
read the first digit. Its removal uses one subtraction. No digit access
operation or precision bound is assumed.
-/

namespace Lumii.PlaneCut.Ram.Halve
noncomputable section
open scoped Classical
open Input Rewrite Reduce Reduce.Table

abbrev Pairs := List (Key × Key)
abbrev Masks := List (List Key)

def diff (p : Key × Key) (x : List Key) : ℝ :=
  (if x.contains p.1 then 1 else 0) - (if x.contains p.2 then 1 else 0)

theorem diff_cases (p : Key × Key) (x : List Key) :
    diff p x = -1 ∨ diff p x = 0 ∨ diff p x = 1 := by
  unfold diff
  split_ifs <;> norm_num

def radix (x : List Key) : Pairs → ℝ
  | [] => 0
  | p::R => (1+diff p x+radix x R)/4

theorem radix_bound (x : List Key) (R : Pairs) : 0 ≤ radix x R ∧ radix x R < 1 := by
  induction R with
  | nil => norm_num [radix]
  | cons p R ih =>
    rw [radix]
    rcases diff_cases p x with h|h|h <;> constructor <;> linarith

def headDiff (u : ℝ) : ℝ := if 1 ≤ 4*u then (if 2 ≤ 4*u then 1 else 0) else -1

theorem head_eq (p : Key × Key) (R : Pairs) (x : List Key) :
    headDiff (radix x (p::R)) = diff p x := by
  obtain ⟨hl,hu⟩ := radix_bound x R
  rw [headDiff,radix]
  rcases diff_cases p x with h|h|h <;> split_ifs <;> linarith

theorem tail_eq (p : Key × Key) (R : Pairs) (x : List Key) :
    4*radix x (p::R) - (1+diff p x) = radix x R := by rw [radix]; ring

theorem mixed_eq (p : Key × Key) (R : Pairs) (x : List Key) :
    (listMixed (p::R) x:ℝ) - diff p x * diff p x = listMixed R x := by
  cases h₁ : x.contains p.1 <;> cases h₂ : x.contains p.2 <;>
    simp only [listMixed,List.filter_cons,diff,h₁,h₂] <;> norm_num

theorem plus_eq (p : Key × Key) (P : Pairs) (x : List Key) :
    listDiscrepancy P x + diff p x = listDiscrepancy (p::P) x := by
  rw [listDiscrepancy,listDiscrepancy,List.map_cons,List.sum_cons,add_comm]
  rfl

theorem minus_eq (p : Key × Key) (P : Pairs) (x : List Key) :
    listDiscrepancy P x - diff p x = listDiscrepancy (p.swap::P) x := by
  rw [← plus_eq,sub_eq_add_neg,show diff p.swap x = -diff p x by
    rw [diff,diff,Prod.fst_swap,Prod.snd_swap,neg_sub]]

def row (R P : Pairs) (x : List Key) : Fin 3 → ℝ :=
  ![radix x R,(listMixed R x:ℝ),listDiscrepancy P x]

def pending (p : Key × Key) (R P : Pairs) (x : List Key) : Fin 4 → ℝ :=
  ![radix x R,(listMixed R x:ℝ),listDiscrepancy (p::P) x,listDiscrepancy (p.swap::P) x]

def cost (l : ℕ) (X : Masks) (R P : Pairs) := (trialCounted l X R P).2

theorem cost_cons (l : ℕ) (x : List Key) (X : Masks) (R P : Pairs) :
    cost l (x::X) R P = (rowTrial l R P x).2 + cost l X R P := rfl

theorem cost_bound (l : ℕ) (x : List Key) (R P : Pairs) :
    listMixed R x+2 ≤ (rowTrial l R P x).2 := by
  rw [rowTrial,streamedCounted_spec]
  dsimp only
  omega

theorem count_le (l : ℕ) (X : Masks) (R P : Pairs) : X.length ≤ cost l X R P := by
  induction X with
  | nil => simp
  | cons x X ih =>
    rw [List.length_cons,cost_cons]
    have := cost_bound l x R P
    omega

end
end Lumii.PlaneCut.Ram.Halve
