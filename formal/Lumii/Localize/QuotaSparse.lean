import Lumii.Localize.QuotaBatch
import Lumii.Localize.QuotaExact
import Lumii.Localize.QuotaCharge

/-!
Exact nearest quota witnesses from the localized family. The cost bounds
count weight-script operations only.
-/

open Lumii.ScoreBound Lumii.WeightScript

namespace Lumii.Localize.Profile

noncomputable section

theorem batch_cost (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {I : Type} (p : I → Point (d+2)) (z : Point (d+2))
      (U : List (List I)), (quotaBatch d p z U).cost ≤ C * (1 + bill (d+2) U) := by
  obtain ⟨k, _, bound⟩ := uniform_cost d
  refine ⟨k+1, Nat.succ_pos _, ?_⟩
  intro I p z U
  have leaf_bound (X : List I) : (quotaLeaf d p z X).cost ≤ (k+1) * (X.length+1)^(d+2) := by
    have h := bound (List.finRange X.length) (by simp) (p ∘ X.get) (fun _ => 1)
      (fun _ => true) z
    rw [Fintype.card_fin] at h
    simp only [quotaLeaf, Code.cost, Expr.cost, Finset.sum_const_zero, add_zero,
      Finset.card_univ, Fintype.card_fin]
    rw [add_mul, one_mul, add_comm]
    exact Nat.add_le_add h ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _))
  simp only [quotaBatch, Code.cost, Code.cost_batch, bill]
  rw [mul_add, mul_one, ← List.sum_map_mul_left, add_comm]
  exact Nat.add_le_add (Nat.succ_pos k) (List.sum_le_sum fun X _ => leaf_bound X)

def sparseProfile {I : Type} [Fintype I] (d : ℕ) (p : I → Point (d+2)) (z : Point (d+2))
    (L : List I) : List (Option (Point (d+2) × ℕ)) :=
  runSlots (fun x => dist x z ^ 2) (quotaBatch d p z (family p L)) (fun _ => 1) (Fintype.card I)

private theorem sparse_dominates {I : Type} [Fintype I] (d : ℕ) (p : I → Point (d+2))
    (z : Point (d+2)) (L : List I) (hL : ∀ i, i ∈ L) (hn : L.Nodup) :
    Dominates (fun x => (captured p x).card) (fun x => dist x z ^ 2)
      (natOffers (quotaBatch d p z (family p L)) (fun _ => 1)) := by
  refine batch_dominates d p z (family p L) (fun _ hX => family_nodup p L hn hX) ?_
  intro x hx
  exact family_cover p L (captured p x) hx (fun i _ => hL i) x
    (fun i hi => (mem_captured p x i).mp hi)

theorem sparse_exact {I : Type} [Fintype I] (d : ℕ) (p : I → Point (d+2))
    (z : Point (d+2)) (L : List I) (hL : ∀ i, i ∈ L) (hn : L.Nodup) :
    Solves (fun x => (captured p x).card) (fun x => dist x z ^ 2) (Fintype.card I)
      (sparseProfile d p z L) :=
  runSlots_solves (sparse_dominates d p z L hL hn) (fun _ => Finset.card_le_univ _)

theorem sparse_keys {I : Type} [Fintype I] (d : ℕ) (p : I → Point (d+2))
    (z : Point (d+2)) (L : List I) (hL : ∀ i, i ∈ L) (hn : L.Nodup) :
    ∀ u ∈ intOffers (quotaBatch d p z (family p L)) (fun _ => 1) 0,
      0 ≤ u.2 ∧ u.2 ≤ (Fintype.card I : ℤ) := by
  intro u hu
  have hu0 := batch_nonneg d p z (family p L) u hu
  have hb : u.2.toNat ≤ Fintype.card I :=
    feed_in_range (sparse_dominates d p z L hL hn) (fun _ => Finset.card_le_univ _) u hu
  refine ⟨hu0, ?_⟩
  calc
    u.2 = (u.2.toNat : ℤ) := (Int.toNat_of_nonneg hu0).symm
    _ ≤ (Fintype.card I : ℤ) := by exact_mod_cast hb

theorem sparse_cost (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {I : Type} [Fintype I] (p : I → Point (d+2)) (z : Point (d+2))
      (L : List I), L.Nodup →
        (quotaBatch d p z (family p L)).cost ≤ C * (1 + Fintype.card I + count p) := by
  obtain ⟨A, hA, hbatch⟩ := batch_cost d
  obtain ⟨B, hB, hfamily⟩ := family_bound (d+2) (by omega)
  refine ⟨A * B, Nat.mul_pos hA hB, ?_⟩
  intro I _ p z L hn
  refine (hbatch p z (family p L)).trans ?_
  rw [mul_assoc, add_assoc, Nat.mul_add B, mul_one]
  exact Nat.mul_le_mul_left A (Nat.add_le_add hB (hfamily p L hn))

end
end Lumii.Localize.Profile
