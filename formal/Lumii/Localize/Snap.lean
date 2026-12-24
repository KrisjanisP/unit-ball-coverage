import Lumii.Localize.Core

open Lumii.ScoreBound
namespace Lumii.Localize
open scoped Classical

/- Keeping each anchor in the active set gives a strict gap after the first group. -/
private theorem snap_finset {I : Type} (v : I → ℝ) (s : Finset I) :
    ∃ b : I → ℝ, (∀ i ∈ s, b i ≤ v i ∧ v i ≤ b i + 1) ∧
      (∀ i ∈ s, ∀ j ∈ s, b i < b j → b i + 1 < b j) ∧
      ∀ i ∈ s, ∃ j ∈ s, b i = v j := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨v, by simp⟩
    obtain ⟨a, ha, hmin⟩ := s.exists_min_image v hs
    let t := s.filter (fun i => v a + 1 < v i)
    have ht : t ⊂ s := Finset.filter_ssubset.mpr ⟨a, ha, by linarith⟩
    obtain ⟨b, hb, hsep, hrep⟩ := ih t ht
    have hgap (i : I) (hi : i ∈ t) : v a + 1 < b i := by
      obtain ⟨j, hj, he⟩ := hrep i hi
      rw [he]
      exact (Finset.mem_filter.mp hj).2
    refine ⟨fun i => if i ∈ t then b i else v a, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hit : i ∈ t
      · simpa only [ite_eq_left hit] using hb i hit
      · simp only [ite_eq_right hit]
        exact ⟨hmin i hi, le_of_not_gt fun h => hit (Finset.mem_filter.mpr ⟨hi, h⟩)⟩
    · intro i _ j _ hij
      by_cases hit : i ∈ t <;> by_cases hjt : j ∈ t <;>
        simp only [hit, hjt, ite_true, ite_false] at hij ⊢
      · exact hsep i hit j hjt hij
      · linarith [hgap i hit]
      · exact hgap j hjt
      · exact (lt_irrefl _ hij).elim
    · intro i _
      by_cases hit : i ∈ t
      · obtain ⟨j, hj, he⟩ := hrep i hit
        exact ⟨j, ht.1 hj, (ite_eq_left hit).trans he⟩
      · exact ⟨a, ha, ite_eq_right hit⟩

theorem snap_exists {I : Type} [Fintype I] (v : I → ℝ) :
    ∃ b : I → ℝ, (∀ i, b i ≤ v i ∧ v i ≤ b i + 1) ∧
      (∀ i j, b i < b j → b i + 1 < b j) ∧ ∀ i, ∃ j, b i = v j := by
  simpa only [Finset.mem_univ, forall_const, true_and] using snap_finset v Finset.univ

theorem snap_injective {I : Type} (q B : I → Point 3)
    (hq : ∀ i j, i ≠ j → 2 < dist (q i) (q j))
    (hb : ∀ i k, B i k ≤ q i k ∧ q i k ≤ B i k + 1) : Function.Injective B := by
  intro i j he
  by_contra hij
  have hdist : dist (q i) (q j) ^ 2 ≤ 3 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc
      _ ≤ ∑ _k : Fin 3, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        have hk : B i k = B j k := congrArg (fun x : Point 3 => x k) he
        rw [Real.dist_eq, sq_abs, sq_le_one_iff_abs_le_one, abs_le]
        constructor <;> linarith [hb i k, hb j k]
      _ = 3 := by simp
  nlinarith [hq i j hij]

theorem snap_separated {I : Type} [Fintype I] (q : I → Point 3)
    (hq : ∀ i j, i ≠ j → 2 < dist (q i) (q j)) :
    ∃ B : I → Point 3, (∀ i k, B i k ≤ q i k ∧ q i k ≤ B i k + 1) ∧
      (∀ i j k, B i k < B j k → B i k + 1 < B j k) ∧ Function.Injective B := by
  choose b hb hsep _ using fun k : Fin 3 => snap_exists (fun i => q i k)
  let B : I → Point 3 := fun i => WithLp.toLp 2 (fun k => b k i)
  exact ⟨B, fun i k => hb k i, fun i j k => hsep k i j,
    snap_injective q B hq (fun i k => hb k i)⟩

end Lumii.Localize
