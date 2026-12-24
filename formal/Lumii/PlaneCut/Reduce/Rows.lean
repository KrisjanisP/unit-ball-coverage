import Lumii.PlaneCut.Reduce.Half
import Lumii.PlaneCut.Reduce.Stream

/-! Count both trial rows and follow only the retained branch. -/

namespace Lumii.PlaneCut.Reduce
noncomputable section
open scoped Classical

/-- The second component counts binomial summands, not execution time. -/
def countedEstimate {K : Type*} (l : ℕ) (M : Finset (Set K))
    (P : List (K × K)) (d : Set K → ℝ) : ℝ × ℕ :=
  ∑ U ∈ M, (streamed l (mixed P U) (d U), mixed P U + 1)

def countedRetain {K : Type*} (l : ℕ) (M : Finset (Set K)) :
    List (K × K) → (Set K → ℝ) → List K × ℕ
  | [], _ => ([], 0)
  | p :: P, d =>
    let a := countedEstimate l M P (d + swing p)
    let b := countedEstimate l M P (d - swing p)
    if a.1 ≤ b.1 then
      let r := countedRetain l M P (d + swing p)
      (p.1 :: r.1, a.2 + b.2 + r.2)
    else
      let r := countedRetain l M P (d - swing p)
      (p.2 :: r.1, a.2 + b.2 + r.2)

private theorem countedEstimate_fst {K : Type*} (l : ℕ) (M : Finset (Set K))
    (P : List (K × K)) (d : Set K → ℝ) :
    (countedEstimate l M P d).1 = estimate l M P d := by
  simp [countedEstimate, streamed_eq_pascal, estimate, Prod.fst_sum]

theorem estimate_arithmetic {K : Type*} (l : ℕ) (M : Finset (Set K))
    (P : List (K × K)) (d : Set K → ℝ) :
    (∑ U ∈ M, (streamedCounted l (mixed P U) (d U)).2) ≤
      15 * (countedEstimate l M P d).2 := by
  rw [countedEstimate, Prod.snd_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun U _ => streamed_charge_le _ _ _

private theorem countedEstimate_snd {K : Type*} (l : ℕ) (M : Finset (Set K))
    (P : List (K × K)) (d : Set K → ℝ) :
    (countedEstimate l M P d).2 ≤ M.card * (P.length + 1) := by
  simp only [countedEstimate, Prod.snd_sum]
  calc
    _ ≤ ∑ _ ∈ M, (P.length + 1) := by
      apply Finset.sum_le_sum
      intro U hU
      exact Nat.add_le_add_right (List.length_filter_le _ P) 1
    _ = _ := by simp

theorem countedRetain_spec {K : Type*} (l : ℕ) (M : Finset (Set K))
    (P : List (K × K)) (d : Set K → ℝ) :
    (countedRetain l M P d).1 = retain l M P d ∧
      (countedRetain l M P d).2 ≤ M.card * P.length * (P.length+1) := by
  induction P generalizing d with
  | nil => simp [countedRetain, retain]
  | cons p P ih =>
    have ha := countedEstimate_snd l M P (d + swing p)
    have hb := countedEstimate_snd l M P (d - swing p)
    simp only [countedRetain, retain, countedEstimate_fst]
    split
    · have h := ih (d + swing p)
      simp only [List.cons.injEq, true_and, List.length_cons]
      constructor
      · exact h.1
      · nlinarith
    · have h := ih (d - swing p)
      simp only [List.cons.injEq, true_and, List.length_cons]
      constructor
      · exact h.1
      · nlinarith

end
end Lumii.PlaneCut.Reduce
