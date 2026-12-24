import Lumii.Driver.VoteBoxes

/-! Clique certificates bound the number of labels hit by one translation.
Pairwise overlap alone does not supply a common translation. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus
noncomputable section
open scoped Classical

variable {n : ℕ} {E : Fin n → Fin n → Prop} {S C : Finset (Fin n)} {i : Fin n} {k : ℕ}

def Clique (E : Fin n → Fin n → Prop) (C : Finset (Fin n)) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → E i j

def neighbors (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (i : Fin n) :
    Finset (Fin n) :=
  (S.erase i).filter (E i)

/-- The budget bounds the clique size still available in the candidate set. -/
inductive CliqueCert (E : Fin n → Fin n → Prop) : Finset (Fin n) → ℕ → Prop where
  | card {S : Finset (Fin n)} {k : ℕ} (small : S.card ≤ k) : CliqueCert E S k
  | color {S : Finset (Fin n)} {k : ℕ} (c : Fin n → ℕ) (bounded : ∀ i ∈ S, c i < k)
      (proper : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → E i j → c i ≠ c j) : CliqueCert E S k
  | peel {S : Finset (Fin n)} {k : ℕ} {i : Fin n} (hi : i ∈ S) (few : (neighbors E S i).card < k)
      (rest : CliqueCert E (S.erase i) k) : CliqueCert E S k
  | branch {S : Finset (Fin n)} {k : ℕ} {i : Fin n} (hi : i ∈ S)
      (rest : CliqueCert E (S.erase i) (k + 1))
      (includeNeighbors : CliqueCert E (neighbors E S i) k) : CliqueCert E S (k + 1)

theorem Clique.erase_subset_neighbors (hC : Clique E C) (hS : C ⊆ S) (hi : i ∈ C) :
    C.erase i ⊆ neighbors E S i := by
  intro j hj
  obtain ⟨hne, hjC⟩ := Finset.mem_erase.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hS hjC⟩, hC i hi j hjC hne.symm⟩

theorem CliqueCert.bound (cert : CliqueCert E S k) :
    ∀ C ⊆ S, Clique E C → C.card ≤ k := by
  induction cert with
  | card small =>
    exact fun _ hS _ => (Finset.card_le_card hS).trans small
  | @color S k c bounded proper =>
    intro C hS hC
    rw [← Finset.card_range k]
    apply Finset.card_le_card_of_injOn c
    · exact fun i hi => Finset.mem_range.mpr (bounded i (hS hi))
    · intro i hi j hj heq
      by_contra hne
      exact proper i (hS hi) j (hS hj) hne (hC i hi j hj hne) heq
  | @peel S k i _ few _ ih =>
    intro C hS hC
    by_cases hi : i ∈ C
    · rw [← Finset.card_erase_add_one hi]
      exact Nat.lt_of_le_of_lt (Finset.card_le_card (hC.erase_subset_neighbors hS hi)) few
    · exact ih C (Finset.subset_erase.mpr ⟨hS, hi⟩) hC
  | @branch S k i _ _ _ ihEx ihIn =>
    intro C hS hC
    by_cases hi : i ∈ C
    · rw [← Finset.card_erase_add_one hi]
      apply Nat.succ_le_succ
      apply ihIn (C.erase i) (hC.erase_subset_neighbors hS hi)
      exact fun a ha b hb => hC a (Finset.erase_subset _ _ ha) b (Finset.erase_subset _ _ hb)
    · exact ihEx C (Finset.subset_erase.mpr ⟨hS, hi⟩) hC

/-- Only the branch taking `i` spends another unit of the global budget. -/
theorem CliqueCert.branch_global {K d : ℕ} (hd : d < K) (hi : i ∈ S)
    (rest : CliqueCert E (S.erase i) (K - d))
    (child : CliqueCert E (neighbors E S i) (K - (d + 1))) :
    CliqueCert E S (K - d) := by
  have h : K - d = K - (d + 1) + 1 := by omega
  rw [h] at rest ⊢
  exact .branch hi rest child

theorem CliqueCert.maximum (cert : CliqueCert E Finset.univ k)
    (hC : Clique E C) (hsize : C.card = k) :
    IsGreatest {m : ℕ | ∃ D, Clique E D ∧ D.card = m} k := by
  refine ⟨⟨C, hC, hsize⟩, ?_⟩
  rintro _ ⟨D, hD, rfl⟩
  exact cert.bound D (Finset.subset_univ _) hD

variable {v w : Fin n → Space} {r δ : ℝ}

def overlap (v : Fin n → Space) (r : ℝ) (i j : Fin n) : Prop :=
  i ≠ j ∧ dist (v i) (v j) ≤ 2 * r

theorem hits_clique (v : Fin n → Space) (r : ℝ) (y : Space) :
    Clique (overlap v r) (hits v r y) := by
  intro i hi j hj hij
  refine ⟨hij, ?_⟩
  rw [two_mul]
  exact (dist_triangle_left (v i) (v j) y).trans
    (add_le_add (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)

/-- The same upper certificate applies to any realization of the labelled edges. -/
theorem CliqueCert.hits_bound (cert : CliqueCert E Finset.univ k)
    (heq : E = overlap w r) (y : Space) : (hits w r y).card ≤ k := by
  rw [heq] at cert
  exact cert.bound _ (Finset.subset_univ _) (hits_clique w r y)

theorem stable_overlap (hδ : 0 ≤ δ)
    (hedges : ∀ i j, i ≠ j →
      (dist (v i) (v j) ≤ 2 * (r - δ) ↔ dist (v i) (v j) ≤ 2 * (r + δ)))
    (hmove : ∀ i, dist (v i) (w i) ≤ δ) : overlap v r = overlap w r := by
  funext i j
  apply propext
  exact ⟨fun h => ⟨h.1, (stable_edges hδ hedges hmove i j h.1).mp h.2⟩,
    fun h => ⟨h.1, (stable_edges hδ hedges hmove i j h.1).mpr h.2⟩⟩

/-- The witness remains a maximum clique. Translation depth is only bounded above. -/
theorem stable_maximum_clique (hδ : 0 ≤ δ)
    (hedges : ∀ i j, i ≠ j →
      (dist (v i) (v j) ≤ 2 * (r - δ) ↔ dist (v i) (v j) ≤ 2 * (r + δ)))
    (hmove : ∀ i, dist (v i) (w i) ≤ δ)
    (cert : CliqueCert (overlap v r) Finset.univ k)
    (hC : Clique (overlap v r) C) (hsize : C.card = k) :
    Clique (overlap w r) C ∧
      IsGreatest {m : ℕ | ∃ D, Clique (overlap w r) D ∧ D.card = m} k ∧
      ∀ y : Space, (hits w r y).card ≤ k := by
  have heq := stable_overlap hδ hedges hmove
  rw [← heq]
  exact ⟨hC, cert.maximum hC hsize, cert.hits_bound heq⟩

end
end Lumii.Driver.Consensus
