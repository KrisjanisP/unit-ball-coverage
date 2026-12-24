import Lumii.PlaneCut.Greedy
import Lumii.PlaneCut.Potential

/-!
Hit every listed heavy trace while keeping the number of meeting pairs
small. The algorithm evaluates the two finite conditional means, never a
set of possible completions. A zero pair rate uses penalty Z itself. This
agrees with omitting the penalty on a positive-mass pool with no contacts,
and still enforces Z = 0 if the pool contains zero-mass choices.
-/

namespace Lumii.PlaneCut.Sample
noncomputable section
open scoped Classical

variable {K : Type*}

def scale (t : ℕ) (d : ℝ) : ℝ := if d = 0 then 1 else 4 * (t : ℝ)^2 * d

def potential (pool : Finset K) (w : K → ℝ) (r : K → K → Prop)
    (heavy : Finset (Set K)) (t n : ℕ) (L : List K) : ℝ :=
  (∑ U ∈ heavy, missMean pool w U n L) +
    pairMean pool w r n L (pairsIn r L) / scale t (rate pool w r)

def draws [Listing K] (pool : Finset K) (hp : pool.Nonempty) (w : K → ℝ) (r : K → K → Prop)
    (heavy : Finset (Set K)) (t : ℕ) : List K :=
  greedy pool hp (potential pool w r heavy t) t []

theorem potential_average (pool : Finset K) (w : K → ℝ) (r : K → K → Prop)
    (heavy : Finset (Set K)) (t n : ℕ) (L : List K)
    (hw : ∑ k ∈ pool, w k = 1) (hs : ∀ x y, r x y ↔ r y x) :
    ∑ k ∈ pool, w k * potential pool w r heavy t n (k::L) =
      potential pool w r heavy t (n+1) L := by
  have hmiss : ∑ k ∈ pool, w k * (∑ U ∈ heavy, missMean pool w U n (k::L)) =
      ∑ U ∈ heavy, missMean pool w U (n+1) L := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun U _ => miss_average pool w U n L hw
  simp only [potential, mul_add, Finset.sum_add_distrib, hmiss, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  have he (k : K) : (pairsIn r (k::L) : ℝ) =
      (pairsIn r L : ℝ) + ((L.filter (fun y => decide (r k y))).length : ℝ) := by
    simp [pairsIn, add_comm]
  simp only [he]
  rw [pair_average pool w r n L _ hw hs]

private theorem rate_nonneg (pool : Finset K) (w : K → ℝ) (r : K → K → Prop)
    (hw : ∀ k ∈ pool, 0 ≤ w k) : 0 ≤ rate pool w r := by
  unfold rate
  refine div_nonneg (Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) ?_) (by norm_num)
  exact Finset.sum_nonneg fun u hu => hw u (Finset.mem_filter.mp hu).1

private theorem initial_pair (t : ℕ) (ht : 0 < t) (d : ℝ) (hd : 0 ≤ d) :
    (t : ℝ) * ((t : ℝ)-1) * d / scale t d ≤ 1 / 4 := by
  unfold scale
  split
  · rename_i h
    simp [h]
  · rename_i h
    have := lt_of_le_of_ne hd (Ne.symm h)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t) hd]

/-- A sample of exactly `t` draws, with repetitions still present. -/
theorem draws_spec [Listing K] (pool : Finset K) (hp : pool.Nonempty) (w : K → ℝ) (r : K → K → Prop)
    (heavy : Finset (Set K)) (t : ℕ) (ht : 0 < t)
    (hw : ∀ k ∈ pool, 0 ≤ w k) (hn : ∑ k ∈ pool, w k = 1)
    (hs : ∀ x y, r x y ↔ r y x)
    (hm : ∑ U ∈ heavy, (1 - mass pool w U)^t ≤ 1/4) :
    let L := draws pool hp w r heavy t
    L.length = t ∧ (∀ k ∈ L, k ∈ pool) ∧ (∀ U ∈ heavy, ∃ k ∈ L, k ∈ U) ∧
      (pairsIn r L : ℝ) ≤ 4 * (t : ℝ)^2 * rate pool w r := by
  let L := draws pool hp w r heavy t
  let d := rate pool w r
  have hd : 0 ≤ d := rate_nonneg pool w r hw
  have hb : 0 < scale t d := by
    unfold scale
    split
    · exact one_pos
    · rename_i h
      have := lt_of_le_of_ne hd (Ne.symm h)
      positivity
  have hstart : potential pool w r heavy t t [] ≤ 1/2 := by
    have h := initial_pair t ht d hd
    simp only [potential, missMean, show ∀ U : Set K, missed U [] by simp [missed],
      ↓reduceIte, pairMean, pairsIn, Nat.cast_zero, List.map_nil, List.sum_nil, mul_zero,
      zero_add]
    exact (add_le_add hm h).trans_eq (by norm_num)
  obtain ⟨hl, hk, hv⟩ := greedy_spec pool hp w hw hn (potential pool w r heavy t) t
    (fun n _ L _ _ => (potential_average pool w r heavy t n L hn hs).le)
  have hfinal : (∑ U ∈ heavy, missMean pool w U 0 L) +
      (pairsIn r L : ℝ) / scale t d ≤ 1/2 := by
    change potential pool w r heavy t 0 L ≤ _ at hv
    simpa only [potential, pairMean, Nat.cast_zero, zero_mul, add_zero, d] using hv.trans hstart
  have hpos : ∀ U ∈ heavy, 0 ≤ missMean pool w U 0 L := by
    intro U _
    simp only [missMean, pow_zero]
    split <;> norm_num
  refine ⟨hl, hk, ?_, ?_⟩
  · intro U hu
    by_contra fail
    have miss : missed U L := fun k hkl hku => fail ⟨k, hkl, hku⟩
    have one := Finset.single_le_sum hpos hu
    rw [show missMean pool w U 0 L = 1 by simp [missMean, miss]] at one
    have hp' : 0 ≤ (pairsIn r L : ℝ) / scale t d := by positivity
    linarith
  · have hless : (pairsIn r L : ℝ) / scale t d < 1 := by
      linarith [Finset.sum_nonneg hpos]
    have hlt := (div_lt_iff₀ hb).mp hless
    rw [one_mul] at hlt
    change (pairsIn r L : ℝ) ≤ 4 * (t : ℝ)^2 * d
    by_cases hz : d = 0
    · rw [scale, ite_eq_left hz] at hlt
      have : pairsIn r L < 1 := by exact_mod_cast hlt
      simp [hz, show pairsIn r L = 0 by omega]
    · simpa [scale, hz] using hlt.le

end
end Lumii.PlaneCut.Sample
