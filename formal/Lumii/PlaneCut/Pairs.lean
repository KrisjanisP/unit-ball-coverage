import Lumii.PlanarCandidates

/-! Pair charges count a meeting in an open parent once per pair. Over a
disjoint family, each ordered pair can contribute to at most two parents. -/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut
noncomputable section

def pairs (S : Finset (Plane × ℝ)) (T : Set Plane) : Finset ((Plane × ℝ) × (Plane × ℝ)) := by
  classical
  exact (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧
    ∃ x ∈ T, ‖x - p.1.1‖ ^ 2 = p.1.2 ∧ ‖x - p.2.1‖ ^ 2 = p.2.2)

private def chosenContact {ι : Type*} (cell : ι → Set Plane)
    (p : (Plane × ℝ) × (Plane × ℝ)) (i : ι) : Plane := by
  classical
  exact if h : ∃ x ∈ cell i, ‖x - p.1.1‖ ^ 2 = p.1.2 ∧
      ‖x - p.2.1‖ ^ 2 = p.2.2 then Classical.choose h else 0

private theorem chosenContact_spec {ι : Type*} (cell : ι → Set Plane)
    (p : (Plane × ℝ) × (Plane × ℝ)) (i : ι)
    (h : ∃ x ∈ cell i, ‖x - p.1.1‖ ^ 2 = p.1.2 ∧
      ‖x - p.2.1‖ ^ 2 = p.2.2) :
    chosenContact cell p i ∈ cell i ∧
      ‖chosenContact cell p i - p.1.1‖ ^ 2 = p.1.2 ∧
      ‖chosenContact cell p i - p.2.1‖ ^ 2 = p.2.2 := by
  classical
  simpa [chosenContact, h] using Classical.choose_spec h

theorem sum_pairs_card_le {ι : Type*} (S : Finset (Plane × ℝ))
    (I : Finset ι) (cell : ι → Set Plane)
    (hdisj : Set.PairwiseDisjoint (↑I : Set ι) cell) :
    ∑ i ∈ I, (pairs S (cell i)).card ≤ 2 * S.card ^ 2 := by
  classical
  have hfiber (p : (Plane × ℝ) × (Plane × ℝ)) :
      (I.filter (fun i => p ∈ pairs S (cell i))).card ≤ 2 := by
    have hc : (I.filter (fun i => p ∈ pairs S (cell i))).card ≤
        (pairPoints p.1 p.2).card := by
      apply Finset.card_le_card_of_injOn (chosenContact cell p)
      · intro i hi
        have hp := (Finset.mem_filter.mp hi).2
        have hp' := (Finset.mem_filter.mp hp).2
        obtain ⟨_, hx, hy⟩ := chosenContact_spec cell p i hp'.2
        exact mem_pairPoints_of_on hp'.1 hx hy
      · intro i hi j hj heq
        by_contra hij
        have hi' := Finset.mem_filter.mp hi
        have hj' := Finset.mem_filter.mp hj
        have xi := (chosenContact_spec cell p i (Finset.mem_filter.mp hi'.2).2.2).1
        have xj := (chosenContact_spec cell p j (Finset.mem_filter.mp hj'.2).2.2).1
        exact (Set.disjoint_left.mp (hdisj hi'.1 hj'.1 hij) xi) (heq ▸ xj)
    exact hc.trans (card_pairPoints_le _ _)
  have heq : (∑ i ∈ I, (pairs S (cell i)).card) =
      ∑ p ∈ S ×ˢ S, (I.filter (fun i => p ∈ pairs S (cell i))).card := by
    simp only [Finset.card_eq_sum_ones, pairs, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    simp [hp]
  rw [heq]
  calc
    _ ≤ ∑ _p ∈ S ×ˢ S, 2 := Finset.sum_le_sum (fun p _ => hfiber p)
    _ = 2 * S.card ^ 2 := by simp [Finset.card_product, pow_two, Nat.mul_comm]

/-- Count each meeting pair once, even if it has two contacts in the cell. -/
def unorderedPairCount (S : Finset (Plane × ℝ)) (T : Set Plane) : ℝ :=
  ((pairs S T).card : ℝ) / 2

theorem sum_unorderedPairCount_le {ι : Type*} (S : Finset (Plane × ℝ))
    (I : Finset ι) (cell : ι → Set Plane)
    (hdisj : Set.PairwiseDisjoint (↑I : Set ι) cell) :
    ∑ i ∈ I, unorderedPairCount S (cell i) ≤ (S.card : ℝ)^2 := by
  have h := sum_pairs_card_le S I cell hdisj
  have hr : (∑ i ∈ I, ((pairs S (cell i)).card : ℝ)) ≤ 2 * (S.card : ℝ)^2 := by
    exact_mod_cast h
  simp only [unorderedPairCount, ← Finset.sum_div]
  linarith

theorem one_level_count {ι : Type*} (S : Finset (Plane × ℝ))
    (I : Finset ι) (cell : ι → Set Plane)
    (hdisj : Set.PairwiseDisjoint (↑I : Set ι) cell)
    (children : ι → ℝ) (ρ t : ℝ) (j : ℕ)
    (hm : 0 < S.card) (hρ : 2 ≤ ρ) (_ht : 0 ≤ t)
    (hchild : ∀ i ∈ I, children i ≤ ρ^2 / 2 +
      512 * t^2 * unorderedPairCount S (cell i) /
        ((S.card : ℝ) / ρ^(j+1))^2) :
    ∑ i ∈ I, children i ≤
      512 * t^2 * (ρ^(j+1))^2 + ρ^2 / 2 * I.card := by
  have hp : 0 < ρ^(j+1) := pow_pos (by linarith) _
  have hm' : (0 : ℝ) < S.card := by exact_mod_cast hm
  have hd : 0 < ((S.card : ℝ) / ρ^(j+1))^2 := sq_pos_of_pos (div_pos hm' hp)
  have hsum := sum_unorderedPairCount_le S I cell hdisj
  have hbound :
      512 * t^2 * (∑ i ∈ I, unorderedPairCount S (cell i)) /
          ((S.card : ℝ) / ρ^(j+1))^2 ≤
        512 * t^2 * (ρ^(j+1))^2 := by
    calc
      _ ≤ 512 * t^2 * (S.card : ℝ)^2 /
          ((S.card : ℝ) / ρ^(j+1))^2 := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum (by positivity)) (le_of_lt hd)
      _ = 512 * t^2 * (ρ^(j+1))^2 := by
        field_simp
  calc
    _ ≤ ∑ i ∈ I, (ρ^2 / 2 +
        512 * t^2 * unorderedPairCount S (cell i) /
          ((S.card : ℝ) / ρ^(j+1))^2) := Finset.sum_le_sum hchild
    _ = ρ^2 / 2 * I.card +
        512 * t^2 * (∑ i ∈ I, unorderedPairCount S (cell i)) /
          ((S.card : ℝ) / ρ^(j+1))^2 := by
            simp [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, mul_comm]
    _ ≤ 512 * t^2 * (ρ^(j+1))^2 + ρ^2 / 2 * I.card := by linarith

end
end Lumii.PlaneCut
