import Lumii.Driver.VoteCliques

open Lumii.Driver.Consensus Lumii.SphereChart

namespace Lumii.Localize
noncomputable section

variable {n : ℕ} {E : Fin n → Fin n → Prop} {C S : Finset (Fin n)} {c : ℕ}

/-- In one batch, keep labels with at least `c` other neighbors in the old set. -/
def peel (E : Fin n → Fin n → Prop) (c : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter (fun i => c ≤ (neighbors E S i).card)

def core (E : Fin n → Fin n → Prop) (c : ℕ) : Finset (Fin n) :=
  (peel E c)^[n] Finset.univ

private theorem clique_subset_iterate (hC : Clique E C) (hc : c < C.card)
    (hS : C ⊆ S) (k : ℕ) : C ⊆ (peel E c)^[k] S := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    refine Finset.mem_filter.mpr ⟨ih hi, ?_⟩
    rw [← Finset.card_erase_add_one hi] at hc
    exact (Nat.le_of_lt_succ hc).trans (Finset.card_le_card (hC.erase_subset_neighbors ih hi))

/-- A clique of size `c + 1` already supplies all `c` required neighbors. -/
theorem clique_subset_core (hC : Clique E C) (hc : c < C.card) : C ⊆ core E c :=
  clique_subset_iterate hC hc (Finset.subset_univ C) n

private theorem peel_fixed (E : Fin n → Fin n → Prop) (c k : ℕ) (hS : S.card ≤ k) :
    peel E c ((peel E c)^[k] S) = (peel E c)^[k] S := by
  induction k generalizing S with
  | zero =>
    have h := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    simp [h, peel]
  | succ k ih =>
    by_cases h : peel E c S = S
    · rw [Function.iterate_fixed h, h]
    · have hlt : (peel E c S).card < S.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, h⟩)
      rw [Function.iterate_succ_apply]
      exact ih (Nat.le_of_lt_succ (hlt.trans_le hS))

/-- Every nonfixed batch removes at least one label, so `n` rounds suffice. -/
theorem peel_core (E : Fin n → Fin n → Prop) (c : ℕ) : peel E c (core E c) = core E c :=
  peel_fixed E c n (Finset.card_fin n).le

theorem core_hits (v : Fin n → Space) (r : ℝ) (y : Space) (c : ℕ)
    (hc : c < (hits v r y).card) : hits v r y ⊆ core (overlap v r) c :=
  clique_subset_core (hits_clique v r y) hc

end
end Lumii.Localize
