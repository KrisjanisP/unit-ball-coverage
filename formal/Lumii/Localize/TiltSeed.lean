import Lumii.Localize.TiltSites

/-! The high center captures all tags except possibly the negative vertical tags. -/

namespace Lumii.Localize.Tilt

open Lumii.ScoreBound
noncomputable section
open scoped Classical

variable {d m e r N : ℕ}

private theorem seed_horizontal (hN : 0 < N) (hm : m ≤ N)
    (j : Fin d) (i : Fin m) (s : Bool) :
    ‖high d N - point (H d N) (fun u => if u = j then spot (A d N) i.val s else 0)‖ ^ 2
      ≤ (R d N)^2 := by
  have hi : (i.val : ℝ) ≤ N := by
    exact_mod_cast i.isLt.le.trans hm
  have hi₀ : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have ha := scale_A d hN
  have hg := scale_gap d hN
  have hlo : -(R d N) ≤ spot (A d N) i.val s := by
    cases s <;> simp only [spot, Bool.false_eq_true, ite_false, ite_true] <;> linarith
  have hhi : spot (A d N) i.val s ≤ R d N := by
    cases s <;> simp only [spot, Bool.false_eq_true, ite_false, ite_true] <;> linarith
  rw [norm_point]
  simp only [high, point_zero, point_succ, sub_self, zero_sub, neg_sq,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  rw [Finset.sum_eq_single j]
  · simpa only [ite_true, eq_self] using sq_le_sq' hlo hhi
  · intro u _ hu
    simp [hu]
  · simp

private theorem seed_axis (z : ℝ)
    (hlo : -(R d N) ≤ H d N - z) (hhi : H d N - z ≤ R d N) :
    ‖high d N - point z (fun _ => 0)‖ ^ 2 ≤ (R d N)^2 := by
  simpa [norm_point, high] using sq_le_sq' hlo hhi

private theorem seed_positive (hN : 0 < N) (he : 2 * e + 1 ≤ N) (i : Fin (e + 1)) :
    ‖high d N - point (spot (R d N) i.val true) (fun _ => 0)‖ ^ 2 ≤ (R d N)^2 := by
  have hi : (i.val : ℝ) ≤ N := by
    exact_mod_cast (Nat.le_of_lt_succ i.isLt).trans (show e ≤ N by omega)
  have hi₀ : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hh := scale_H d hN
  have hr := scale_R d hN
  have hr₀ := radius_pos d hN
  apply seed_axis <;> simp only [spot, ite_true] <;> linarith

private theorem seed_pad (hN : 0 < N) (i : Fin r) :
    ‖high d N - point (padVal i) (fun _ => 0)‖ ^ 2 ≤ (R d N)^2 := by
  obtain ⟨hi₀, hi⟩ := padVal_range i
  have hh := scale_H d hN
  have hr := scale_R d hN
  have hr₀ := radius_pos d hN
  have hN₀ : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  apply seed_axis <;> linarith

/-- The high center misses at most the `e + 1` negative vertical labels and the `e` extras. -/
theorem seed_count (hN : 0 < N) (hm : m ≤ N) (he : 2 * e + 1 ≤ N) :
    Fintype.card (Tag d m e r) ≤
      (captured (sites (d := d) (m := m) (e := e) (r := r) N)
        ((R d N)⁻¹ • high d N)).card + (2 * e + 1) := by
  let B := captured (sites (d := d) (m := m) (e := e) (r := r) N) ((R d N)⁻¹ • high d N)
  let neg : Finset (Label 1 (e + 1)) :=
    (Finset.univ : Finset (Fin (e + 1))).image fun i => (0, i, false)
  let S : Finset (Tag d m e r) := (∅ : Finset (Label d m)).disjSum
    (neg.disjSum (Finset.univ.disjSum (∅ : Finset (Fin r))))
  have hsub : Finset.univ \ B ⊆ S := by
    rintro (⟨j, i, s⟩ | (⟨j, i, b⟩ | (i | i))) hi
    · exact ((Finset.mem_sdiff.mp hi).2 ((in_ball hN (high d N) _).2
        (seed_horizontal hN hm j i s))).elim
    · cases b with
      | false =>
        rw [Finset.inr_mem_disjSum, Finset.inl_mem_disjSum, Subsingleton.elim j 0]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      | true =>
        exact ((Finset.mem_sdiff.mp hi).2 ((in_ball hN (high d N) _).2
          (seed_positive hN he i))).elim
    · simp [S]
    · exact ((Finset.mem_sdiff.mp hi).2 ((in_ball hN (high d N) _).2
        (seed_pad hN i))).elim
  have hneg : neg.card ≤ e + 1 := Finset.card_image_le.trans (by simp)
  have hS : S.card ≤ 2 * e + 1 := by
    simp only [S, Finset.card_disjSum, Finset.card_empty, Finset.card_univ,
      Fintype.card_fin, Nat.zero_add, Nat.add_zero]
    omega
  have hmiss := (Finset.card_le_card hsub).trans hS
  have htotal := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
  rw [Finset.card_univ] at htotal
  change Fintype.card (Tag d m e r) ≤ B.card + (2 * e + 1)
  omega

end
end Lumii.Localize.Tilt
