import Lumii.ScoreBound.Model

/-! Distinct realizable maximum-cardinality sets require distinct exact scores. -/

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

private def W {I : Type} (T : Finset I) (i : I) : ℝ :=
  if i ∈ T then 2 else 1

private theorem binary_W {I : Type} (T : Finset I) : binary (W T) := by
  intro i
  by_cases hi : i ∈ T <;> simp [W, hi]

private theorem prize_W {I : Type} (B T : Finset I) :
    prize B (W T) = (B.card : ℝ) + ((B ∩ T).card : ℝ) := by
  calc
    prize B (W T) = ∑ i ∈ B, (1 + if i ∈ T then 1 else 0 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ T <;> norm_num [W, hi]
    _ = _ := by
      rw [Finset.sum_add_distrib,
        ← Finset.sum_filter (fun i => i ∈ T) (fun _ => (1 : ℝ)), Finset.filter_mem_eq_inter]
      simp

private theorem W_add {I : Type} (S T : Finset I) :
    W S + W T = W (S ∪ T) + W (S ∩ T) := by
  funext i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [W, hS, hT, add_comm]

private theorem prize_W_le {I : Type} {B T : Finset I} {K : ℕ} (hB : B.card ≤ K) :
    prize B (W T) ≤ (K : ℝ) + ((min K T.card : ℕ) : ℝ) := by
  rw [prize_W]
  have h1 : (B ∩ T).card ≤ K := le_trans (Finset.card_le_card Finset.inter_subset_left) hB
  have h2 : (B ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
  have hmin : (B ∩ T).card ≤ min K T.card := le_min h1 h2
  exact add_le_add (Nat.cast_le.mpr hB) (Nat.cast_le.mpr hmin)

private theorem score_W_le {I X : Type} {range : X → Finset I} {F : Finset (Score I)} {K : ℕ}
    (hmax : ∀ x, (range x).card ≤ K) (h : Exact range F)
    {f : Score I} (hfF : f ∈ F) (T : Finset I) :
    f (W T) ≤ (K : ℝ) + ((min K T.card : ℕ) : ℝ) := by
  obtain ⟨x, _, hle, _⟩ := h (W T) (binary_W T)
  exact le_trans (hle f hfF) (prize_W_le (hmax x))

theorem count_forms {I X A : Type} [Fintype A] (range : X → Finset I) (S : A → Finset I) (K : ℕ)
    (hin : Function.Injective S) (hreal : ∀ a, ∃ x, range x = S a)
    (hcard : ∀ a, (S a).card = K) (hmax : ∀ x, (range x).card ≤ K)
    (F : Finset (Score I)) (hf : ∀ f ∈ F, Preserves f) (h : Exact range F) :
    Fintype.card A ≤ F.card := by
  have hexists : ∀ a : A, ∃ f : ↥F, f.1 (W (S a)) = 2 * (K : ℝ) := by
    intro a
    obtain ⟨x, hopt, _, f, hfF, hfx⟩ := h (W (S a)) (binary_W (S a))
    obtain ⟨y, hy⟩ := hreal a
    have hlow : 2 * (K : ℝ) ≤ prize (range x) (W (S a)) := by
      have hpy : prize (range y) (W (S a)) = 2 * (K : ℝ) := by
        rw [hy, prize_W, Finset.inter_self, hcard a]
        ring
      linarith [hopt y]
    have hhigh : prize (range x) (W (S a)) ≤ 2 * (K : ℝ) := by
      have h1 := prize_W_le (T := S a) (hmax x)
      rw [hcard a, min_self] at h1
      linarith
    exact ⟨⟨f, hfF⟩, by linarith⟩
  let sel : A → ↥F := fun a => Classical.choose (hexists a)
  have hsel_spec : ∀ a : A, (sel a).1 (W (S a)) = 2 * (K : ℝ) :=
    fun a => Classical.choose_spec (hexists a)
  have hsel : Function.Injective sel := by
    intro a b hab
    have hfa : (sel a).1 (W (S a)) = 2 * (K : ℝ) := hsel_spec a
    have hfb : (sel a).1 (W (S b)) = 2 * (K : ℝ) := by
      rw [hab]
      exact hsel_spec b
    have hpres : (sel a).1 (W (S a)) + (sel a).1 (W (S b)) =
        (sel a).1 (W (S a ∪ S b)) + (sel a).1 (W (S a ∩ S b)) :=
      hf (sel a).1 (sel a).2 _ _ _ _ (W_add (S a) (S b))
    have hunion : (sel a).1 (W (S a ∪ S b)) ≤ 2 * (K : ℝ) := by
      have h1 := score_W_le hmax h (sel a).2 (S a ∪ S b)
      have h2 : ((min K (S a ∪ S b).card : ℕ) : ℝ) ≤ (K : ℝ) :=
        Nat.cast_le.mpr (min_le_left _ _)
      linarith
    have hinter : (sel a).1 (W (S a ∩ S b)) ≤ (K : ℝ) + ((S a ∩ S b).card : ℝ) := by
      have h1 := score_W_le hmax h (sel a).2 (S a ∩ S b)
      have h2 : ((min K (S a ∩ S b).card : ℕ) : ℝ) ≤ ((S a ∩ S b).card : ℝ) :=
        Nat.cast_le.mpr (min_le_right _ _)
      linarith
    have hcard_ge : K ≤ (S a ∩ S b).card := by
      have hreal_le : (K : ℝ) ≤ ((S a ∩ S b).card : ℝ) := by linarith
      exact Nat.cast_le.mp hreal_le
    have hSa : S a ∩ S b = S a :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard a]; exact hcard_ge)
    have hSb : S a ∩ S b = S b :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard b]; exact hcard_ge)
    exact hin (hSa.symm.trans hSb)
  calc
    Fintype.card A ≤ Fintype.card ↥F := Fintype.card_le_of_injective sel hsel
    _ = F.card := Fintype.card_coe F

end
end Lumii.ScoreBound
