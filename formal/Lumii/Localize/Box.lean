import Lumii.Localize.Core

/-!
In a box of fixed side length, one closed unit ball covers a constant fraction
of the labels. The grid used to prove this is not part of the algorithm.
-/

open Lumii.ScoreBound
namespace Lumii.Localize
noncomputable section
open scoped Classical

variable {I : Type} {D : ℕ}

def boxedSide (side : ℕ) (p : I → Point D) (s : Finset I) : Prop :=
  ∀ j, ∃ a : ℝ, ∀ i ∈ s, a ≤ p i j ∧ p i j ≤ a + (side : ℝ)

private theorem boxed_four {p : I → Point D} {s : Finset I} (hb : boxed p s) :
    boxedSide 4 p s := by
  simpa [boxedSide, boxed] using hb

private theorem cell_dist (hD : 2 ≤ D) (x y : Point D)
    (h : ∀ j, |(D : ℝ) * (x j - y j)| ≤ 1) : dist x y ≤ 1 := by
  have hd : (2 : ℝ) ≤ D := by exact_mod_cast hD
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq]
  apply le_of_mul_le_mul_left _ (show 0 < (D : ℝ) ^ 2 by positivity)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _j : Fin D, (1 : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [PiLp.sub_apply, ← mul_pow]
      exact sq_le_sq' (abs_le.mp (h j)).1 (abs_le.mp (h j)).2
    _ = (D : ℝ) := by simp
    _ ≤ (D : ℝ) ^ 2 * 1 ^ 2 := by nlinarith

private theorem box_fibre (side : ℕ) (hD : 2 ≤ D) (p : I → Point D) (s : Finset I)
    (hb : boxedSide side p s) :
    ∃ t ⊆ s, s.card ≤ (side * D + 1) ^ D * t.card ∧
      ∃ x : Point D, ∀ i ∈ t, dist x (p i) ≤ 1 := by
  choose a ha using hb
  let u (i : I) (j : Fin D) := (D : ℝ) * (p i j - a j)
  have bins (i : I) (j : Fin D) : ∃ b : Fin (side * D + 1), i ∈ s →
      (b.val : ℝ) ≤ u i j ∧ u i j < (b.val : ℝ) + 1 := by
    by_cases hi : i ∈ s
    · obtain ⟨hl, hr⟩ := ha j i hi
      have h0 : 0 ≤ u i j := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hl)
      have hside : u i j ≤ ((side * D : ℕ) : ℝ) := by
        rw [Nat.cast_mul, mul_comm (side : ℝ)]
        exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hr) (Nat.cast_nonneg _)
      exact ⟨⟨⌊u i j⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hside)⟩,
        fun _ => ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose code hc using bins
  let cells : Finset (Choice D (side * D + 1)) := Finset.univ
  let fibre (b : Choice D (side * D + 1)) := s.filter (fun i => code i = b)
  obtain ⟨b, _, hmax⟩ := cells.exists_max_image (fun b => (fibre b).card) Finset.univ_nonempty
  refine ⟨fibre b, Finset.filter_subset _ _, ?_, ?_⟩
  · have h := Finset.card_le_mul_card_image_of_maps_to
      (show ∀ i ∈ s, code i ∈ cells from fun _ _ => Finset.mem_univ _)
      (fibre b).card hmax
    rw [mul_comm]
    simpa only [cells, Finset.card_univ, choice_card] using h
  · by_cases ht : (fibre b).Nonempty
    · obtain ⟨k, hk⟩ := ht
      have hu (i : I) (hi : i ∈ fibre b) (j : Fin D) :
          ((b j).val : ℝ) ≤ u i j ∧ u i j < ((b j).val : ℝ) + 1 := by
        obtain ⟨hs, he⟩ := Finset.mem_filter.mp hi
        rw [← he]
        exact hc i j hs
      refine ⟨p k, fun i hi => cell_dist hD _ _ fun j => ?_⟩
      rw [show (D : ℝ) * (p k j - p i j) = u k j - u i j by unfold u; ring, abs_le]
      constructor <;> linarith [hu k hk j, hu i hi j]
    · exact ⟨0, fun i hi => (ht ⟨i, hi⟩).elim⟩

theorem wide_size (side : ℕ) (hD : 2 ≤ D) (p : I → Point D) (s : Finset I)
    (hb : boxedSide side p s)
    {k : ℕ} (hk : ∀ x : Point D, (s.filter (fun i => dist x (p i) ≤ 1)).card ≤ k) :
    s.card ≤ (side * D + 1) ^ D * k := by
  obtain ⟨t, hts, hcard, x, hx⟩ := box_fibre side hD p s hb
  refine hcard.trans (Nat.mul_le_mul_left _ ((Finset.card_le_card ?_).trans (hk x)))
  exact fun i hi => Finset.mem_filter.mpr ⟨hts hi, hx i hi⟩

theorem box_size (hD : 2 ≤ D) (p : I → Point D) (s : Finset I) (hb : boxed p s)
    {k : ℕ} (hk : ∀ x : Point D, (s.filter (fun i => dist x (p i) ≤ 1)).card ≤ k) :
    s.card ≤ (4 * D + 1) ^ D * k :=
  wide_size 4 hD p s (boxed_four hb) hk

private theorem pow_choose_bound (m D : ℕ) :
    (m + 1) ^ D ≤ ((2 * D) ^ D + 2 ^ D * D.factorial) * (1 + m.choose D) := by
  by_cases hm : m < 2 * D
  · refine (Nat.pow_le_pow_left hm D).trans ?_
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  · calc
      _ ≤ (2 * (m + 1 - D)) ^ D := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ D * (m + 1 - D) ^ D := mul_pow _ _ _
      _ ≤ 2 ^ D * m.descFactorial D := Nat.mul_le_mul_left _ (m.pow_sub_le_descFactorial D)
      _ = 2 ^ D * D.factorial * m.choose D := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _)

theorem wide_bound (side D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℕ, 0 < C ∧ ∀ {I : Type} (p : I → Point D) (s : Finset I),
      s.Nonempty → boxedSide side p s →
      (s.card + 1) ^ D ≤ C * (s.card + (feasible p s).card) := by
  let B := (side * D + 1) ^ D
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B ^ D * ((2 * D) ^ D + 2 ^ D * D.factorial), by positivity, ?_⟩
  intro I p s hs hb
  obtain ⟨t, hts, hcard, x, hx⟩ := box_fibre side hD p s hb
  have hf : t.card.choose D ≤ (feasible p s).card := by
    rw [← Finset.card_powersetCard]
    apply Finset.card_le_card
    intro r hr
    obtain ⟨hrt, hd⟩ := Finset.mem_powersetCard.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hrt.trans hts, hd⟩,
      x, fun i hi => hx i (hrt hi)⟩
  calc
    _ ≤ (B * (t.card + 1)) ^ D := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.pow_le_pow_left (Nat.add_le_add hcard hB) _
    _ = B ^ D * (t.card + 1) ^ D := mul_pow _ _ _
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ ((pow_choose_bound t.card D).trans
        (Nat.mul_le_mul_left _ (Nat.add_le_add (Finset.card_pos.mpr hs) hf)))

theorem box_bound (D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℕ, 0 < C ∧ ∀ {I : Type} (p : I → Point D) (s : Finset I),
      s.Nonempty → boxed p s →
      (s.card + 1) ^ D ≤ C * (s.card + (feasible p s).card) := by
  obtain ⟨C, hC, h⟩ := wide_bound 4 D hD
  exact ⟨C, hC, fun p s hs hb => h p s hs (boxed_four hb)⟩

end
end Lumii.Localize
