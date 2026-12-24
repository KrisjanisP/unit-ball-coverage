import Lumii.Localize.QuotaBatch
import Lumii.Localize.QuotaExact
import Lumii.Localize.Greedy
import Lumii.Localize.Online

/-! Nearest translations for every quota of a partial matching. -/

open Lumii.ScoreBound Lumii.Driver.Consensus Lumii.SphereChart Lumii.Localize.Implicit

namespace Lumii.Localize.Profile

noncomputable section
open scoped Classical

def pairProfile {n : ℕ} (p q B : Fin n → Space) (z : Space) :=
  runSlots (fun x => dist x z ^ 2) (quotaBatch 1 (shifts p q) z (online p B)) (fun _ => 1) n

theorem pair_exact {n : ℕ} (p q B : Fin n → Space) (z : Space)
    (hp : Separated p) (hq : Separated q)
    (hc : ∀ i j, B i j ≤ q i j ∧ q i j ≤ B i j + 1)
    (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j) (hi : Function.Injective B) :
    Solves (fun x => (contacts p q x).card) (fun x => dist x z ^ 2) n (pairProfile p q B z) ∧
      (∀ u ∈ intOffers (quotaBatch 1 (shifts p q) z (online p B)) (fun _ => 1) 0,
        0 ≤ u.2 ∧ u.2 ≤ (n : ℤ)) := by
  let L : List (Fin n × Fin n) := Finset.univ.toList
  have hn : L.Nodup := Finset.nodup_toList _
  have ha : ∀ e, e ∈ L := by simp [L]
  obtain ⟨_, hbf, hfb⟩ := perm_properties (batches_perm p B hi L hn ha)
  obtain ⟨_, hob, hbo⟩ := perm_properties (online_perm p B hg)
  have hnodup (X) (hx : X ∈ online p B) : X.Nodup := by
    obtain ⟨W, hw, hxw⟩ := hob X hx
    obtain ⟨Y, hy, hwy⟩ := hbf W hw
    exact (hxw.trans hwy).symm.nodup (family_nodup _ _ hn hy)
  have hcover (x : Space) (hx : (captured (shifts p q) x).Nonempty) :
      ∃ X ∈ online p B, ∀ e ∈ captured (shifts p q) x, e ∈ X := by
    obtain ⟨Y, hy, hs⟩ := keys_cover p q B hc L ha x hx
    obtain ⟨W, hw, hwy⟩ := hfb Y hy
    obtain ⟨X, hX, hxw⟩ := hbo W hw
    exact ⟨X, hX, fun e he => (hxw.trans hwy).mem_iff.mpr (hs e he)⟩
  have hd := batch_dominates 1 (shifts p q) z (online p B) hnodup hcover
  have hb (x : Space) : (contacts p q x).card ≤ n := by
    rw [← Finset.card_image_of_injOn (contacts_matching hp hq x).1]
    simpa only [Fintype.card_fin] using Finset.card_le_univ ((contacts p q x).image Prod.fst)
  refine ⟨runSlots_solves hd hb, fun u hu => ?_⟩
  have hnon := batch_nonneg 1 (shifts p q) z (online p B) u hu
  have hcap := feed_in_range hd hb u hu
  refine ⟨hnon, ?_⟩
  calc
    u.2 = (u.2.toNat : ℤ) := (Int.toNat_of_nonneg hnon).symm
    _ ≤ (n : ℤ) := by exact_mod_cast hcap

/-- A filled quota slot gives the full contact matching at a closest feasible
translation. An empty slot rules out a matching of that size or larger. -/
theorem pair_lookup {n : ℕ} (p q B : Fin n → Space) (z : Space)
    (hp : Separated p) (hq : Separated q)
    (hc : ∀ i j, B i j ≤ q i j ∧ q i j ≤ B i j + 1)
    (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j) (hi : Function.Injective B)
    (q0 : ℕ) :
    match (pairProfile p q B z)[q0]?.getD none with
    | none => ∀ x J, MatchingAt p q x J → J.card < q0
    | some u => MatchingAt p q u.1 (contacts p q u.1) ∧
        u.2 = (contacts p q u.1).card ∧ q0 ≤ u.2 ∧
        ∀ x J, MatchingAt p q x J → q0 ≤ J.card → dist u.1 z ^ 2 ≤ dist x z ^ 2 := by
  have hs := (pair_exact p q B z hp hq hc hg hi).1.2 q0
  cases h : (pairProfile p q B z)[q0]?.getD none with
  | none =>
    rw [h] at hs
    exact fun x _ hm => (Finset.card_le_card hm.subset).trans_lt (hs x)
  | some u =>
    rw [h] at hs
    exact ⟨contacts_matching hp hq u.1, hs.1, hs.2.1, fun x _ hm hq0 =>
      (hs.2.2 x (hq0.trans (Finset.card_le_card hm.subset))).1⟩

end
end Lumii.Localize.Profile
