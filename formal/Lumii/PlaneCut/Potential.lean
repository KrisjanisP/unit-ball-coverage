import Mathlib

/-! Exact conditional mean of a missed trace and of the pair count. -/

namespace Lumii.PlaneCut.Sample

noncomputable section
open scoped Classical

variable {K : Type*}

def mass (pool : Finset K) (w : K → ℝ) (U : Set K) : ℝ :=
  ∑ k ∈ pool.filter (· ∈ U), w k

/-- Half the probability of a related ordered pair of independent draws. -/
def rate (pool : Finset K) (w : K → ℝ) (r : K → K → Prop) : ℝ :=
  (∑ k ∈ pool, w k * mass pool w {y | r k y}) / 2

def missed (U : Set K) (L : List K) : Prop := ∀ k ∈ L, k ∉ U

def missMean (pool : Finset K) (w : K → ℝ) (U : Set K)
    (n : ℕ) (L : List K) : ℝ :=
  if missed U L then (1 - mass pool w U)^n else 0

def pairMean (pool : Finset K) (w : K → ℝ) (r : K → K → Prop)
    (n : ℕ) (L : List K) (Z : ℝ) : ℝ :=
  Z + (n : ℝ) * (L.map (fun k => mass pool w {y | r k y})).sum +
    (n : ℝ) * ((n : ℝ) - 1) * rate pool w r

theorem miss_average (pool : Finset K) (w : K → ℝ) (U : Set K)
    (n : ℕ) (L : List K) (hw : ∑ k ∈ pool, w k = 1) :
    ∑ k ∈ pool, w k * missMean pool w U n (k :: L) =
      missMean pool w U (n + 1) L := by
  classical
  by_cases h : missed U L
  · have hm : ∑ k ∈ pool, (if k ∉ U then w k else 0) = 1 - mass pool w U := by
      have hs : (∑ k ∈ pool, (if k ∉ U then w k else 0)) +
          (∑ k ∈ pool, (if k ∈ U then w k else 0)) = 1 := by
        rw [← Finset.sum_add_distrib, ← hw]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hku : k ∈ U <;> simp [hku]
      have : (∑ k ∈ pool, (if k ∈ U then w k else 0)) = mass pool w U := by
        simp [mass, Finset.sum_filter]
      linarith
    calc
      _ = (∑ k ∈ pool, (if k ∉ U then w k else 0)) * (1 - mass pool w U)^n := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        have hc : missed U (k :: L) ↔ k ∉ U := by
          change (∀ x ∈ k :: L, x ∉ U) ↔ k ∉ U
          simp only [List.mem_cons, forall_eq_or_imp]
          exact and_iff_left h
        by_cases hku : k ∈ U <;> simp [missMean, hc, hku]
      _ = missMean pool w U (n + 1) L := by
        rw [hm]
        simp only [missMean, h, ↓reduceIte, pow_succ]
        ring
  · have hc (k : K) : ¬ missed U (k :: L) := by
      intro hc
      apply h
      intro x hx
      exact hc x (List.mem_cons_of_mem k hx)
    simp [missMean, h, hc]

private theorem prefix_sum (pool : Finset K) (w : K → ℝ) (r : K → K → Prop)
    (hs : ∀ x y, r x y ↔ r y x) (L : List K) :
    (∑ k ∈ pool, w k * ((L.filter (fun y => decide (r k y))).length : ℝ)) =
      (L.map (fun y => mass pool w {z | r y z})).sum := by
  classical
  induction L with
  | nil => simp
  | cons y L ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    rw [← ih]
    simp only [mass, Finset.sum_filter, Set.mem_ofPred_eq]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : r k y
    · have h' : r y k := (hs k y).mp h
      simp [h, h', Nat.cast_add, mul_add, add_comm]
    · have h' : ¬ r y k := fun hy => h ((hs k y).mpr hy)
      simp [h, h']

theorem pair_average (pool : Finset K) (w : K → ℝ) (r : K → K → Prop)
    (n : ℕ) (L : List K) (Z : ℝ) (hw : ∑ k ∈ pool, w k = 1)
    (hs : ∀ x y, r x y ↔ r y x) :
    ∑ k ∈ pool, w k * pairMean pool w r n (k :: L)
      (Z + ((L.filter (fun y => decide (r k y))).length : ℝ)) =
      pairMean pool w r (n + 1) L Z := by
  classical
  have hr : (∑ k ∈ pool, w k * mass pool w {y | r k y}) = 2 * rate pool w r := by
    dsimp [rate]
    ring
  have hp := prefix_sum pool w r hs L
  calc
    _ = (∑ k ∈ pool, w k * Z) +
        (∑ k ∈ pool, w k * ((L.filter (fun y => decide (r k y))).length : ℝ)) +
        (n : ℝ) * (∑ k ∈ pool, w k * mass pool w {y | r k y}) +
        ((n : ℝ) * (L.map (fun k => mass pool w {y | r k y})).sum +
          (n : ℝ) * ((n : ℝ) - 1) * rate pool w r) * (∑ k ∈ pool, w k) := by
      simp only [pairMean, List.map_cons, List.sum_cons]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = pairMean pool w r (n + 1) L Z := by
      rw [← Finset.sum_mul, hw, one_mul, hp, hr]
      simp only [pairMean, Nat.cast_add, Nat.cast_one]
      ring

end
end Lumii.PlaneCut.Sample
