import Lumii.Localize.OfferInt
import Lumii.Localize.QuotaScan

/-! Stream the signed integer offers into the quota table, then scan it. -/

namespace Lumii.Localize.Profile

open Lumii.WeightScript Lumii.ScoreBound

noncomputable section

variable {X I : Type}

def natOffers (Q : Code X I) (w : I → ℕ) : List (X × ℕ) :=
  (intOffers Q (fun i => (w i : ℤ)) 0).map (fun u => (u.1, u.2.toNat))

private def callback (cost : X → ℝ) (t : ℕ → Option (X × ℕ)) (u : X × ℤ) :
    ℕ → Option (X × ℕ) :=
  Function.update t u.2.toNat (choose cost (t u.2.toNat) (some (u.1, u.2.toNat)))

def runTable (cost : X → ℝ) (Q : Code X I) (w : I → ℕ) (N : ℕ) :
    List (Option (X × ℕ)) :=
  scan cost (feed (callback cost) Q (fun i => (w i : ℤ)) 0 (fun _ => none)) 0 (N + 1)

theorem runTable_eq (cost : X → ℝ) (Q : Code X I) (w : I → ℕ) (N : ℕ) :
    runTable cost Q w N = answers cost (natOffers Q w) N := by
  rw [runTable, feed_eq, answers, collect, natOffers, List.foldl_map]
  rfl

theorem natOffers_length (Q : Code X I) (w : I → ℕ) :
    (natOffers Q w).length ≤ Q.cost := by
  simpa only [natOffers, List.length_map] using
    intOffers_length Q (fun i => (w i : ℤ)) 0

theorem natOffers_cast (Q : Code X I) (w : I → ℕ)
    (h : ∀ u ∈ offers Q (fun i => (w i : ℝ)) 0, 0 ≤ u.2) :
    (natOffers Q w).map (fun u => (u.1, (u.2 : ℝ))) =
      offers Q (fun i => (w i : ℝ)) 0 := by
  have hc : (intOffers Q (fun i => (w i : ℤ)) 0).map (fun u => (u.1, (u.2 : ℝ))) =
      offers Q (fun i => (w i : ℝ)) 0 := by
    simpa only [Int.cast_natCast, Int.cast_zero] using offers_cast Q (fun i => (w i : ℤ)) 0
  rw [← hc, natOffers, List.map_map]
  apply List.map_congr_left
  intro u hu
  have hm : (u.1, (u.2 : ℝ)) ∈ offers Q (fun i => (w i : ℝ)) 0 := by
    rw [← hc]
    exact List.mem_map_of_mem hu
  have hr : 0 ≤ (u.2 : ℝ) := h _ hm
  have hn : 0 ≤ u.2 := by exact_mod_cast hr
  have he : (u.2.toNat : ℝ) = (u.2 : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
  exact Prod.ext rfl he

theorem runTable_spec {level : X → ℕ} {cost : X → ℝ} {Q : Code X I} {w : I → ℕ} {N : ℕ}
    (hd : Dominates level cost (natOffers Q w)) (hb : ∀ x, level x ≤ N) (q : ℕ) :
    match (runTable cost Q w N)[q]?.getD none with
    | none => ∀ x, level x < q
    | some u => u ∈ natOffers Q w ∧ u.2 = level u.1 ∧ q ≤ u.2 ∧
        ∀ x, q ≤ level x → cost u.1 ≤ cost x ∧ (cost x = cost u.1 → level x ≤ u.2) := by
  rw [runTable_eq]
  exact answers_spec hd hb q

end

end Lumii.Localize.Profile
