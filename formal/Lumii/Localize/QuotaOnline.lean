import Lumii.Localize.QuotaPairs
import Lumii.Localize.QuotaSparse
import Lumii.Localize.Stream

/-!
Exact nearest quota witnesses on the online pair batches.
The charge is for the quota weight script only, and the width bounds
the number of pairs in each leaf.
-/

open Lumii.ScoreBound Lumii.Driver.Consensus Lumii.SphereChart
  Lumii.Localize.Implicit Lumii.WeightScript

namespace Lumii.Localize.Profile

theorem pair_online :
    ∃ C : ℕ, 0 < C ∧ ∀ {n : ℕ} (p q B : Fin n → Space) (z : Space),
      Separated p → Separated q →
      (∀ i j, B i j ≤ q i j ∧ q i j ≤ B i j + 1) →
      (∀ i k j, B i j < B k j → B i j + 1 < B k j) → Function.Injective B →
      Solves (fun x => (contacts p q x).card) (fun x => dist x z ^ 2) n (pairProfile p q B z) ∧
      (quotaBatch 1 (shifts p q) z (online p B)).cost ≤ C * (1 + n^2 + count (shifts p q)) ∧
      ∀ X ∈ online p B, X.length ≤ 216 * n := by
  obtain ⟨A, hA, hbatch⟩ := batch_cost 1
  obtain ⟨D, hD, hbill⟩ := batches_bill
  refine ⟨A * D, Nat.mul_pos hA hD, fun {n} p q B z hp hq hc hg hi => ?_⟩
  refine ⟨(pair_exact p q B z hp hq hc hg hi).1, ?_, (root_cost p B hg).2.2⟩
  refine (hbatch (shifts p q) z (online p B)).trans ?_
  rw [(perm_properties (online_perm p B hg)).1, mul_assoc, add_assoc, Nat.mul_add D, mul_one]
  exact Nat.mul_le_mul_left A (Nat.add_le_add hD (hbill p q B hc hi))

/-- Use the anchors produced by the greedy scan on each sorted target coordinate. -/
theorem pair_online_greedy :
    ∃ C : ℕ, 0 < C ∧ ∀ {n : ℕ} (p q : Fin n → Space) (z : Space),
      Separated p → Separated q →
      ∃ B : Fin n → Space,
        (∀ i j, B i j ≤ q i j ∧ q i j ≤ B i j + 1) ∧
        (∀ i k j, B i j < B k j → B i j + 1 < B k j) ∧ Function.Injective B ∧
        (∀ k, (ordered (fun i => q i k) (List.finRange n)).map (fun i => (i, B i k)) =
          greedy (fun i => q i k) (List.finRange n)) ∧
        Solves (fun x => (contacts p q x).card) (fun x => dist x z ^ 2) n (pairProfile p q B z) ∧
        (quotaBatch 1 (shifts p q) z (online p B)).cost ≤ C * (1 + n^2 + count (shifts p q)) ∧
        ∀ X ∈ online p B, X.length ≤ 216 * n := by
  obtain ⟨C, hC, h⟩ := pair_online
  refine ⟨C, hC, fun {n} p q z hp hq => ?_⟩
  obtain ⟨B, hc, hg, hi, ho⟩ := greedy_separated q hq
  exact ⟨B, hc, hg, hi, ho, h p q B z hp hq hc hg hi⟩

end Lumii.Localize.Profile
