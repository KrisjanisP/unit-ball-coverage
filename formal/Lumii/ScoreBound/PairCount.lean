import Mathlib

/-! A function constant on pairs has a small image. Count each
fixed point twice so that every nonempty fibre contributes at least two. -/

namespace Lumii.ScoreBound

open scoped Classical

theorem pair_count {A B : Type} [Fintype A] (I : Finset A) (g : A → A)
    (hs : (I.filter fun a => g a = a).card ≤ 1) (f : A → B) (hf : ∀ a, f (g a) = f a) :
    (Finset.univ.image f).card ≤ Fintype.card A - I.card / 2 := by
  let F : Finset A := Finset.univ.filter fun a => g a = a
  have hsum : (Finset.univ.image f).card * 2 ≤ Fintype.card A + F.card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image f Finset.univ,
      Finset.card_eq_sum_card_fiberwise (f := f) (s := F) (t := Finset.univ.image f)
        (fun a _ => Finset.mem_image_of_mem f (Finset.mem_univ a)),
      ← Finset.sum_add_distrib, ← Nat.nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum (Finset.univ.image f) _ 2 fun b hb => ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    by_cases hga : g a = a
    · change 1 + 1 ≤ _
      refine Nat.add_le_add ?_ ?_
      · exact Finset.one_le_card.mpr ⟨a, by simp⟩
      · exact Finset.one_le_card.mpr ⟨a, by simp [F, hga]⟩
    · refine Nat.le_trans ?_ (Nat.le_add_right _ _)
      change 1 < _
      exact Finset.one_lt_card.mpr ⟨a, by simp, g a, by simp [hf a], fun h => hga h.symm⟩
  have hF : F.card ≤ (I.filter fun a => g a = a).card + (Finset.univ \ I).card :=
    calc
      F.card ≤ ((I.filter fun a => g a = a) ∪ (Finset.univ \ I)).card := by
        refine Finset.card_le_card fun a ha => ?_
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff] at ha ⊢
        by_cases hI : a ∈ I
        · exact Or.inl ⟨hI, ha⟩
        · exact Or.inr hI
      _ ≤ (I.filter fun a => g a = a).card + (Finset.univ \ I).card :=
        Finset.card_union_le _ _
  have hsdiff : (Finset.univ \ I).card = Fintype.card A - I.card := Finset.card_univ_sdiff I
  have hI : I.card ≤ Fintype.card A := Finset.card_le_univ I
  omega

end Lumii.ScoreBound
