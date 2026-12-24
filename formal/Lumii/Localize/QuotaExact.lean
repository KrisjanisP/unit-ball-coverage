import Lumii.Localize.QuotaPlace
import Lumii.Localize.QuotaStore

/-! Exact nearest witnesses for all quotas, with bounded signed offer keys. -/

namespace Lumii.Localize.Profile

open Lumii.Reduction Lumii.SphereChart Lumii.WeightScript Lumii.ScoreBound

noncomputable section

def Solves {X : Type} (level : X → ℕ) (cost : X → ℝ) (N : ℕ)
    (out : List (Option (X × ℕ))) : Prop :=
  out.length = N + 1 ∧ ∀ q : ℕ, match out[q]?.getD none with
  | none => ∀ x, level x < q
  | some u => u.2 = level u.1 ∧ q ≤ u.2 ∧
      ∀ x, q ≤ level x → cost u.1 ≤ cost x ∧ (cost x = cost u.1 → level x ≤ u.2)

theorem runSlots_solves {X I : Type} {level : X → ℕ} {cost : X → ℝ} {Q : Code X I}
    {w : I → ℕ} {N : ℕ} (hd : Dominates level cost (natOffers Q w))
    (hb : ∀ x, level x ≤ N) : Solves level cost N (runSlots cost Q w N) := by
  rw [Solves, runSlots_eq]
  refine ⟨scan_length _ _ _ _, ?_⟩
  intro q
  have hs := runTable_spec hd hb q
  cases h : (runTable cost Q w N)[q]?.getD none with
  | none => simpa only [h] using hs
  | some u =>
    rw [h] at hs
    exact hs.2

variable {ι : Type} [Fintype ι]

def quotaProfile (L : List ι) (d : ℕ) (p : ι → Vec (d+2)) (r : ι → ℝ) (s : ι → Bool)
    (z : Vec (d+2)) : List (Option (Vec (d+2) × ℕ)) :=
  runSlots (fun x => dist x z ^ 2) (placeProfile L d p r s z).compile (fun _ => 1)
    (Fintype.card ι)

private theorem hitCount_le_card {E : Type} [MetricSpace E] (p : ι → E) (r : ι → ℝ)
    (s : ι → Bool) (x : E) : hitCount p r s x ≤ Fintype.card ι := by
  unfold hitCount
  exact Finset.card_le_univ _

theorem quota_exact (L : List ι) (hL : ∀ i, i ∈ L) (d : ℕ) (p : ι → Vec (d+2))
    (r : ι → ℝ) (s : ι → Bool) (z : Vec (d+2)) (hr : ∀ i, 0 ≤ r i) :
    Solves (hitCount p r s) (fun x => dist x z ^ 2) (Fintype.card ι)
      (quotaProfile L d p r s z) :=
  runSlots_solves (place_dominates L hL d p r s z hr) (hitCount_le_card p r s)

theorem quota_keys (L : List ι) (hL : ∀ i, i ∈ L) (d : ℕ) (p : ι → Vec (d+2))
    (r : ι → ℝ) (s : ι → Bool) (z : Vec (d+2)) (hr : ∀ i, 0 ≤ r i) :
    ∀ u ∈ intOffers (placeProfile L d p r s z).compile (fun _ => 1) 0,
      0 ≤ u.2 ∧ u.2 ≤ (Fintype.card ι : ℤ) := by
  intro u hu
  let P := placeProfile L d p r s z
  have hc : (intOffers P.compile (fun _ => 1) 0).map (fun v => (v.1, (v.2 : ℝ))) =
      offers P.compile (fun _ => 1) 0 := by
    simpa only [Int.cast_one, Int.cast_zero] using offers_cast P.compile (fun _ => 1) 0
  have hm : (u.1, (u.2 : ℝ)) ∈ offers P.compile (fun _ => 1) 0 := by
    rw [← hc]
    exact List.mem_map_of_mem hu
  have hv := (compile_seen P (fun _ => 1) (u.1, (u.2 : ℝ))).1 hm
  have hreal : 0 ≤ (u.2 : ℝ) := seen_nonneg (fun _ => zero_le_one) hv
  have hn : 0 ≤ u.2 := by exact_mod_cast hreal
  have hb : u.2.toNat ≤ Fintype.card ι :=
    feed_in_range (place_dominates L hL d p r s z hr) (hitCount_le_card p r s) u hu
  refine ⟨hn, ?_⟩
  calc
    u.2 = (u.2.toNat : ℤ) := (Int.toNat_of_nonneg hn).symm
    _ ≤ (Fintype.card ι : ℤ) := by exact_mod_cast hb

end

end Lumii.Localize.Profile
