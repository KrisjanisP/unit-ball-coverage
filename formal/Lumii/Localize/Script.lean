import Lumii.Localize.Search

/-!
The geometry fixes the leaf order and all weight wires. Each bank reads
the labels in one leaf's tape order, retaining the incoming incumbent.
-/

open Lumii.ScoreBound Lumii.Driver Lumii.PlaneCut Lumii.Reduction Lumii.WeightScript

namespace Lumii.Localize
noncomputable section

variable {I : Type}

private def leaf (d : ℕ) (p : I → Point (d+2)) (X : List I) : Code (Point (d+2)) I :=
  .bank Finset.univ (fun j => .var (X.get j))
    (place (List.finRange X.length) d (p ∘ X.get) (fun _ => 1) (fun _ => true)).compile

def script (d : ℕ) (p : I → Point (d+2)) (L : List I) : Code (Point (d+2)) I :=
  .seq (Code.batch (family p L) (leaf d p)) (.offer 0)

private theorem leaf_run (d : ℕ) (p : I → Point (d+2)) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (X : List I) (a : Winner (d+2)) :
    (leaf d p X).run w 0 a = best a (probe d p w X) := by
  simp only [leaf,Code.run,Finset.mem_univ,↓reduceIte,Expr.eval]
  exact Search.compile_run _ (w ∘ X.get) (fun j => hw (X.get j)) a

theorem script_run (d : ℕ) (p : I → Point (d+2)) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (L : List I) :
    (script d p L).run w 0 (0,-1) = result d p w L := by
  simp only [script,Code.run,Code.run_batch,leaf_run d p w hw,result,sweep]

private theorem leaf_cost (d k : ℕ) (hk : (planFactor+8) * ((4+3*d : ℕ) : ℝ) ≤ k)
    (p : I → Point (d+2)) (X : List I) :
    (leaf d p X).cost ≤ (k+1) * (X.length+1)^(d+2) := by
  have hc := (placement_schedule (List.finRange X.length) (by simp)
    (fun i => List.mem_finRange i) d (p ∘ X.get) (fun _ => 1)
    (fun _ => true) (fun _ => zero_le_one)).1
  rw [Fintype.card_fin] at hc
  have h : (place (List.finRange X.length) d (p ∘ X.get) (fun _ => 1)
      (fun _ => true)).compile.cost ≤ k * (X.length+1)^(d+2) := by
    exact_mod_cast hc.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  simp only [leaf,Code.cost,Expr.cost,Finset.sum_const_zero,add_zero,Finset.card_univ,
    Fintype.card_fin]
  rw [add_mul,one_mul,add_comm]
  exact Nat.add_le_add h ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _))

theorem script_cost (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {I : Type} (p : I → Point (d+2)) (L : List I),
      (script d p L).cost ≤ C * (1 + bill (d+2) (family p L)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((planFactor+8) * ((4+3*d : ℕ) : ℝ))
  refine ⟨k+1,Nat.succ_pos _,?_⟩
  intro I p L
  simp only [script,Code.cost,Code.cost_batch,bill]
  rw [mul_add,mul_one,← List.sum_map_mul_left,add_comm]
  exact Nat.add_le_add (Nat.succ_pos k) (List.sum_le_sum fun X _ => leaf_cost d k hk.le p X)

end
end Lumii.Localize
