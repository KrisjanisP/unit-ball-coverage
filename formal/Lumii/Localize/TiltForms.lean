import Lumii.ScoreBound.Model

/-! Distinguishing realizable patterns when larger ranges miss a common core. -/

namespace Lumii.Localize.Tilt
noncomputable section
open scoped Classical
open Lumii.ScoreBound

variable {I X A : Type}

private def W (a c : ℝ) (T : Finset I) (i : I) : ℝ :=
  if i ∈ T then c else a

private theorem binary_W (a c : ℝ) (T : Finset I) (i : I) :
    W a c T i = a ∨ W a c T i = c := by
  by_cases hi : i ∈ T <;> simp [W, hi]

private theorem prize_W (a c : ℝ) (B T : Finset I) :
    prize B (W a c T) = a * B.card + (c - a) * (B ∩ T).card := by
  calc
    prize B (W a c T) = ∑ i ∈ B, (a + if i ∈ T then c - a else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ T <;> simp [W, hi]
    _ = _ := by
      rw [Finset.sum_add_distrib,
        ← Finset.sum_filter (fun i => i ∈ T) (fun _ => c - a), Finset.filter_mem_eq_inter]
      simp [mul_comm, sub_mul]

private theorem W_add (a c : ℝ) (S T : Finset I) :
    W a c S + W a c T = W a c (S ∪ T) + W a c (S ∩ T) := by
  funext i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [W, hS, hT, add_comm]

private theorem prize_bound {B T U : Finset I} {K h : ℕ} {a c : ℝ}
    (ha : 0 ≤ a) (hac : a < c) (hgap : a * (h : ℝ) < c * (U.card : ℝ))
    (hB : B.card ≤ K ∨ (Disjoint B U ∧ B.card + U.card ≤ K + h)) (hU : U ⊆ T) :
    prize B (W a c T) ≤ a * K + (c - a) * T.card ∧
    (K < T.card → prize B (W a c T) < a * K + (c - a) * T.card) := by
  rw [prize_W]
  have hd := sub_pos.mpr hac
  rcases hB with hsmall | ⟨hdis, hlarge⟩
  · have hbase := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsmall) ha
    constructor
    · have hT : (B ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
      exact add_le_add hbase (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hT) hd.le)
    · intro hK
      have hT : (B ∩ T).card < T.card :=
        lt_of_le_of_lt ((Finset.card_le_card Finset.inter_subset_left).trans hsmall) hK
      exact add_lt_add_of_le_of_lt hbase (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hT) hd)
  · have hmiss : (B ∩ T).card + U.card ≤ T.card := by
      rw [← Finset.card_union_of_disjoint (hdis.mono_left Finset.inter_subset_left)]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right hU)
    have hbase : a * ((B.card : ℝ) + U.card) ≤ a * ((K : ℝ) + h) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hlarge) ha
    have hboost : (c - a) * (((B ∩ T).card : ℝ) + U.card) ≤ (c - a) * T.card :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hmiss) hd.le
    have hlt : a * B.card + (c - a) * (B ∩ T).card < a * K + (c - a) * T.card := by
      linarith only [hbase, hboost, hgap]
    exact ⟨hlt.le, fun _ => hlt⟩

theorem distinguish [Fintype A] (R : X → Finset I) (S : A → Finset I) (U : Finset I)
    (K h : ℕ) (a c : ℝ) (ha : 0 ≤ a) (hac : a < c)
    (hgap : a * (h : ℝ) < c * (U.card : ℝ)) (hin : Function.Injective S)
    (hreal : ∀ b, ∃ x, R x = S b) (hcard : ∀ b, (S b).card = K)
    (hcommon : ∀ b, U ⊆ S b)
    (hmax : ∀ x, (R x).card ≤ K ∨ (Disjoint (R x) U ∧ (R x).card + U.card ≤ K + h))
    (F : Finset (Score I)) (hf : ∀ f ∈ F, Preserves f)
    (he : ∀ w : I → ℝ, (∀ i, w i = a ∨ w i = c) → ∃ x,
      (∀ y, prize (R y) w ≤ prize (R x) w) ∧ (∀ f ∈ F, f w ≤ prize (R x) w) ∧
      ∃ f ∈ F, f w = prize (R x) w) : Fintype.card A ≤ F.card := by
  have bound : ∀ f ∈ F, ∀ T : Finset I, U ⊆ T →
      f (W a c T) ≤ a * K + (c - a) * T.card ∧
      (K < T.card → f (W a c T) < a * K + (c - a) * T.card) := by
    intro f hfF T hT
    obtain ⟨x, _, hle, _⟩ := he (W a c T) (binary_W a c T)
    obtain ⟨hw, hs⟩ := prize_bound ha hac hgap (hmax x) hT
    exact ⟨(hle f hfF).trans hw, fun hK => lt_of_le_of_lt (hle f hfF) (hs hK)⟩
  have hexists : ∀ b : A, ∃ f : ↥F, f.1 (W a c (S b)) = c * K := by
    intro b
    obtain ⟨x, hopt, _, f, hfF, hfx⟩ := he (W a c (S b)) (binary_W a c (S b))
    obtain ⟨y, hy⟩ := hreal b
    have hlow := hopt y
    rw [hy, prize_W, Finset.inter_self, hcard b, ← hfx] at hlow
    have hhigh := (bound f hfF _ (hcommon b)).1
    rw [hcard b] at hhigh
    exact ⟨⟨f, hfF⟩, (le_antisymm hhigh hlow).trans (by ring)⟩
  let sel : A → ↥F := fun b => Classical.choose (hexists b)
  have spec : ∀ b, (sel b).1 (W a c (S b)) = c * K :=
    fun b => Classical.choose_spec (hexists b)
  have hsel : Function.Injective sel := by
    intro b d hbd
    by_contra hne
    have hK : K < (S b ∪ S d).card := by
      by_contra! hle
      have hb : S b = S b ∪ S d :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [hcard b]; exact hle)
      have hd : S d = S b ∪ S d :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [hcard d]; exact hle)
      exact hne (hin (hb.trans hd.symm))
    have hunion := (bound _ (sel b).2 (S b ∪ S d)
      (Finset.Subset.trans (hcommon b) Finset.subset_union_left)).2 hK
    have hinter := (bound _ (sel b).2 (S b ∩ S d)
      (Finset.subset_inter (hcommon b) (hcommon d))).1
    have hpres := hf _ (sel b).2 _ _ _ _ (W_add a c (S b) (S d))
    have hfd : (sel b).1 (W a c (S d)) = c * K := by rw [hbd, spec]
    rw [spec b, hfd] at hpres
    have hsize := Finset.card_union_add_card_inter (S b) (S d)
    rw [hcard b, hcard d] at hsize
    have hsum := congrArg (fun n : ℕ => (c - a) * (n : ℝ)) hsize
    simp only [Nat.cast_add] at hsum
    linarith only [hunion, hinter, hpres, hsum]
  exact (Fintype.card_le_of_injective sel hsel).trans_eq (Fintype.card_coe F)

end
end Lumii.Localize.Tilt
