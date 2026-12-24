import Lumii.Driver.VoteCliques
import Lumii.Driver.VoteStability

/-! Fixed-size families of labelled cliques and stability of their mean queries.
The branch identities concern finite sets, not an enumeration program. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus
noncomputable section
open scoped Classical

variable {n : ℕ} {E : Fin n → Fin n → Prop} {S C : Finset (Fin n)} {i : Fin n} {k : ℕ}

def kCliques (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (k : ℕ) :
    Finset (Finset (Fin n)) :=
  S.powerset.filter fun C => C.card = k ∧ Clique E C

theorem mem_kCliques : C ∈ kCliques E S k ↔ C ⊆ S ∧ C.card = k ∧ Clique E C := by
  simp only [kCliques, Finset.mem_filter, Finset.mem_powerset]

theorem kCliques_zero (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) :
    kCliques E S 0 = {∅} := by
  ext C
  rw [mem_kCliques, Finset.card_eq_zero, Finset.mem_singleton]
  refine ⟨fun h => h.2.1, ?_⟩
  rintro rfl
  simp [Clique]

theorem CliqueCert.kCliques_empty (cert : CliqueCert E S k) :
    kCliques E S (k + 1) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro C hC
  obtain ⟨hS, hsize, hc⟩ := mem_kCliques.mp hC
  exact Nat.not_succ_le_self k (hsize.symm.le.trans (cert.bound C hS hc))

/-- Strictly fewer than `k` neighbors rules out only cliques using `i`. -/
theorem kCliques_peel (_hi : i ∈ S) (few : (neighbors E S i).card < k) :
    kCliques E S (k + 1) = kCliques E (S.erase i) (k + 1) := by
  ext C
  rw [mem_kCliques, mem_kCliques, Finset.subset_erase]
  constructor
  · rintro ⟨hS, hsize, hc⟩
    refine ⟨⟨hS, ?_⟩, hsize, hc⟩
    intro hi
    have hlt := (Finset.card_le_card (hc.erase_subset_neighbors hS hi)).trans_lt few
    exact hlt.ne (Nat.succ.inj ((Finset.card_erase_add_one hi).trans hsize))
  · exact fun h => ⟨h.1.1, h.2⟩

private theorem mem_kCliques_insert (hsym : Std.Symm E) (hi : i ∈ S)
    (hC : C ∈ kCliques E (neighbors E S i) k) :
    insert i C ∈ kCliques E S (k + 1) := by
  obtain ⟨hN, hsize, hc⟩ := mem_kCliques.mp hC
  obtain ⟨hS, hnot⟩ := Finset.subset_erase.mp (hN.trans (Finset.filter_subset _ _))
  refine mem_kCliques.mpr ⟨Finset.insert_subset_iff.mpr ⟨hi, hS⟩, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hnot, hsize]
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | haC <;>
      rcases Finset.mem_insert.mp hb with rfl | hbC
    · exact (hab rfl).elim
    · exact (Finset.mem_filter.mp (hN hbC)).2
    · exact hsym.symm _ _ (Finset.mem_filter.mp (hN haC)).2
    · exact hc a haC b hbC hab

theorem kCliques_branch (hsym : Std.Symm E) (hi : i ∈ S) :
    kCliques E S (k + 1) = kCliques E (S.erase i) (k + 1) ∪
      (kCliques E (neighbors E S i) k).image (insert i) := by
  ext C
  rw [Finset.mem_union, Finset.mem_image]
  constructor
  · intro hC
    obtain ⟨hS, hsize, hc⟩ := mem_kCliques.mp hC
    by_cases h : i ∈ C
    · refine Or.inr ⟨C.erase i, mem_kCliques.mpr ⟨hc.erase_subset_neighbors hS h,
        Nat.succ.inj ((Finset.card_erase_add_one h).trans hsize), ?_⟩, Finset.insert_erase h⟩
      exact fun a ha b hb => hc a (Finset.erase_subset _ _ ha) b (Finset.erase_subset _ _ hb)
    · exact Or.inl (mem_kCliques.mpr ⟨Finset.subset_erase.mpr ⟨hS, h⟩, hsize, hc⟩)
  · rintro (hC | ⟨D, hD, rfl⟩)
    · obtain ⟨hS, hc⟩ := mem_kCliques.mp hC
      exact mem_kCliques.mpr ⟨hS.trans (Finset.erase_subset _ _), hc⟩
    · exact mem_kCliques_insert hsym hi hD

theorem kCliques_branch_disjoint (E : Fin n → Fin n → Prop) (S : Finset (Fin n))
    (i : Fin n) (k : ℕ) :
    Disjoint (kCliques E (S.erase i) (k + 1))
      ((kCliques E (neighbors E S i) k).image (insert i)) := by
  apply Finset.disjoint_left.mpr
  intro C hC h
  obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp h
  exact Finset.notMem_erase i S ((mem_kCliques.mp hC).1 (Finset.mem_insert_self i D))

theorem card_kCliques_branch (hsym : Std.Symm E) (hi : i ∈ S) :
    (kCliques E S (k + 1)).card = (kCliques E (S.erase i) (k + 1)).card +
      (kCliques E (neighbors E S i) k).card := by
  have inv : Set.LeftInvOn (fun C : Finset (Fin n) => C.erase i) (insert i)
      ↑(kCliques E (neighbors E S i) k) := by
    intro C hC
    apply Finset.erase_insert
    intro h
    exact Finset.notMem_erase i S (Finset.mem_filter.mp ((mem_kCliques.mp hC).1 h)).1
  rw [kCliques_branch hsym hi, Finset.card_union_of_disjoint (kCliques_branch_disjoint E S i k),
    Finset.card_image_of_injOn inv.injOn]

variable {v w : Fin n → Space} {r δ : ℝ}

/-- Preserve every nonempty clique's labelled hit set, even if different cliques
have the same mean. The endpoint tests use only the original votes. -/
theorem stable_clique_means (hδ : 0 ≤ δ)
    (hedges : ∀ i j, i ≠ j →
      (dist (v i) (v j) ≤ 2 * (r - δ) ↔ dist (v i) (v j) ≤ 2 * (r + δ)))
    (hmove : ∀ i, dist (v i) (w i) ≤ δ) (hk : 0 < k)
    (hend : ∀ C ∈ kCliques (overlap v r) Finset.univ k,
      hits v (r - 2 * δ) (meanVote v C) = hits v (r + 2 * δ) (meanVote v C)) :
    kCliques (overlap v r) Finset.univ k = kCliques (overlap w r) Finset.univ k ∧
      ∀ C ∈ kCliques (overlap v r) Finset.univ k,
        hits w r (meanVote w C) = hits v r (meanVote v C) := by
  refine ⟨by rw [stable_overlap hδ hedges hmove], ?_⟩
  intro C hC
  have hsize := (mem_kCliques.mp hC).2.1
  exact stable_mean_hits hδ (Finset.card_pos.mp (hsize.symm ▸ hk)) hmove (hend C hC)

/-- Group by hit count without identifying label sets that give equal means. -/
theorem stable_clique_mean_counts (hδ : 0 ≤ δ)
    (hedges : ∀ i j, i ≠ j →
      (dist (v i) (v j) ≤ 2 * (r - δ) ↔ dist (v i) (v j) ≤ 2 * (r + δ)))
    (hmove : ∀ i, dist (v i) (w i) ≤ δ) (hk : 0 < k)
    (hend : ∀ C ∈ kCliques (overlap v r) Finset.univ k,
      hits v (r - 2 * δ) (meanVote v C) = hits v (r + 2 * δ) (meanVote v C)) (m : ℕ) :
    (kCliques (overlap w r) Finset.univ k).filter (fun C => (hits w r (meanVote w C)).card = m) =
      (kCliques (overlap v r) Finset.univ k).filter (fun C => (hits v r (meanVote v C)).card = m) := by
  obtain ⟨hfamily, hhits⟩ := stable_clique_means hδ hedges hmove hk hend
  rw [← hfamily]
  apply Finset.filter_congr
  intro C hC
  rw [hhits C hC]

end
end Lumii.Driver.Consensus
