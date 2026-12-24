import Lumii.PlaneCut.Reduce.Bias
import Lumii.PlaneCut.Order

/-! Pad once to a power of two and recover slot frequencies as key masses. -/

namespace Lumii.PlaneCut.Reduce
noncomputable section
open scoped Classical
variable {K : Type*}

def pad [Listing K] (F : Finset K) : List K :=
  let L := Listing.enumerate F
  L ++ L.take (2 ^ Nat.clog 2 F.card - F.card)

def weight (L : List K) (k : K) : ℝ := (L.count k : ℝ) / L.length

theorem weight_of_not_mem {L : List K} {k : K} (hk : k ∉ L) : weight L k = 0 := by
  rw [weight, List.count_eq_zero_of_not_mem hk, Nat.cast_zero, zero_div]

theorem pad_spec [Listing K] (F : Finset K) (h : F.Nonempty) :
    (pad F).length = 2 ^ Nat.clog 2 F.card ∧
    (pad F).length < 2 * F.card ∧
    (∀ k, k ∈ pad F ↔ k ∈ F) ∧
    ∀ k ∈ F, 1 / (2 * (F.card : ℝ)) ≤ weight (pad F) k ∧
      weight (pad F) k ≤ 2 / (F.card : ℝ) := by
  have hp : 0 < F.card := Finset.card_pos.mpr h
  have hlo := Nat.le_pow_clog (by decide : 1 < 2) F.card
  have hhi : 2 ^ Nat.clog 2 F.card < 2 * F.card := by
    by_cases hc : F.card = 1
    · simp [hc]
    · have hcard : 1 < F.card := by omega
      have hcpos := Nat.clog_pos (by decide : 1 < 2) hcard
      have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hcard
      have he : (Nat.clog 2 F.card).pred + 1 = Nat.clog 2 F.card := Nat.sub_add_cancel hcpos
      rw [← he, Nat.pow_succ]
      omega
  have hlen : (pad F).length = 2 ^ Nat.clog 2 F.card := by
    simp only [pad, List.length_append, List.length_take, Listing.length]
    rw [min_eq_left (by omega)]
    omega
  have hm : ∀ k, k ∈ pad F ↔ k ∈ F := by
    intro k
    simp only [pad, List.mem_append, Listing.mem]
    constructor
    · rintro (hk | hk)
      · exact hk
      · exact Listing.mem.mp (List.mem_of_mem_take hk)
    · intro hk; exact Or.inl hk
  refine ⟨hlen, hlen ▸ hhi, hm, ?_⟩
  intro k hk
  have hcount1 : (Listing.enumerate F).count k = 1 :=
    List.count_eq_one_of_mem (Listing.nodup F) (Listing.mem.mpr hk)
  have hcount2 : ((Listing.enumerate F).take (2 ^ Nat.clog 2 F.card - F.card)).count k ≤ 1 := by
    apply List.nodup_iff_count_le_one.mp
    exact (Listing.nodup F).take
  have hcount : 1 ≤ (pad F).count k ∧ (pad F).count k ≤ 2 := by
    simp only [pad, List.count_append, hcount1]
    omega
  have hcardr : (0 : ℝ) < F.card := by exact_mod_cast hp
  have hlenpos : (0 : ℝ) < (pad F).length := by exact_mod_cast (show 0 < (pad F).length by omega)
  have hlenhi : ((pad F).length : ℝ) ≤ 2 * F.card := by exact_mod_cast (Nat.le_of_lt (hlen ▸ hhi))
  have hlenlo : (F.card : ℝ) ≤ (pad F).length := by exact_mod_cast (show F.card ≤ (pad F).length by omega)
  have hc1 : (1 : ℝ) ≤ (pad F).count k := by exact_mod_cast hcount.1
  have hc2 : ((pad F).count k : ℝ) ≤ 2 := by exact_mod_cast hcount.2
  unfold weight
  constructor
  · apply (div_le_div_iff₀ (by positivity) hlenpos).2
    nlinarith
  · apply (div_le_div_iff₀ hlenpos hcardr).2
    nlinarith

theorem freq_eq (L : List K) (F : Finset K) (h : ∀ k ∈ L, k ∈ F) (U : Set K) :
    freq L U = ∑ k ∈ F with k ∈ U, weight L k := by
  have aux : hits L U = ∑ k ∈ F with k ∈ U, (L.count k : ℝ) := by
    induction L with
    | nil => simp [hits]
    | cons a L ih =>
      have ha : a ∈ F := h a (by simp)
      have ht : ∀ k ∈ L, k ∈ F := by intro k hk; exact h k (by simp [hk])
      simp only [hits, List.map_cons, List.sum_cons] at ⊢
      rw [show (List.map (mark U) L).sum = hits L U by rfl, ih ht]
      simp only [List.count_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.sum_add_distrib]
      have hs : (∑ k ∈ F with k ∈ U, (if (a == k) = true then (1 : ℝ) else 0)) = mark U a := by
        simp [mark, ha]
      rw [hs]
      ring
  unfold freq weight
  rw [aux, Finset.sum_div]

theorem sum_weight (L : List K) (F : Finset K) (h : ∀ k ∈ L, k ∈ F)
    (hn : 0 < L.length) : ∑ k ∈ F, weight L k = 1 := by
  have hf := freq_eq L F h Set.univ
  simp only [Set.mem_univ, Finset.filter_true] at hf
  rw [← hf]
  have hh : hits L Set.univ = L.length := by
    clear h hn hf
    induction L with
    | nil => simp [hits]
    | cons a L ih => simp [hits, mark] at ih ⊢; linarith
  simp [freq, hh, Nat.ne_of_gt hn]

end
end Lumii.PlaneCut.Reduce
