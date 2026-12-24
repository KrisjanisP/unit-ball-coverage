import Lumii.Localize.TiltData

namespace Lumii.Localize.Tilt

open Lumii.ScoreBound
noncomputable section
open scoped Classical

variable {d m e r : ℕ}

def HasNeg (S : Finset (Tag d m e r)) : Prop :=
  (∃ i : Fin (e + 1), Sum.inr (Sum.inl (0, i, false)) ∈ S) ∨
    ∃ i : Fin e, Sum.inr (Sum.inr (Sum.inl i)) ∈ S

theorem subset_profile (hm : 0 < m) (S : Finset (Tag d m e r))
    (hh : ∀ j k l, Sum.inl (j, k, true) ∈ S → Sum.inl (j, l, false) ∈ S → k ≤ l)
    (hv : ∀ k l, Sum.inr (Sum.inl (0, k, true)) ∈ S →
      Sum.inr (Sum.inl (0, l, false)) ∈ S → k ≤ l) :
    ∃ b : Pick d m e, S ⊆ profile r b := by
  obtain ⟨a, ha⟩ := extends_pattern hm S.toLeft (by simpa only [Finset.mem_toLeft] using hh)
  obtain ⟨c, hc⟩ := extends_pattern (Nat.succ_pos e) S.toRight.toLeft (by
    intro j
    rw [Subsingleton.elim j 0]
    simpa only [Finset.mem_toLeft, Finset.mem_toRight] using hv)
  refine ⟨(a, c), ?_⟩
  simp only [profile, Finset.subset_disjSum]
  exact ⟨ha, hc, Finset.subset_univ _, Finset.subset_univ _⟩

theorem no_neg (hm : 0 < m) (S : Finset (Tag d m e r)) (h : ¬ HasNeg S) :
    Disjoint S (common d m e r) ∧ S.card + (common d m e r).card ≤ K d m e r + d * (m - 1) := by
  let pos : Finset (Label 1 (e + 1)) := Finset.univ.image fun i => (0, i, true)
  let T : Finset (Tag d m e r) :=
    Finset.univ.disjSum (pos.disjSum ((∅ : Finset (Fin e)).disjSum Finset.univ))
  have hsub : S ⊆ T := by
    simp only [T, Finset.subset_disjSum]
    refine ⟨Finset.subset_univ _, ?_, ?_, Finset.subset_univ _⟩
    · rintro ⟨j, i, b⟩ hi
      rw [Subsingleton.elim j 0] at hi ⊢
      cases b with
      | false => exact (h (.inl ⟨i, by simpa using hi⟩)).elim
      | true => exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · intro i hi
      exact (h (.inr ⟨i, by simpa using hi⟩)).elim
  constructor
  · apply Disjoint.mono_left hsub
    rw [Finset.disjoint_left]
    rintro (x | (⟨j, i, b⟩ | (i | i))) hx <;> simp [T, pos, common] at hx ⊢
    simp [hx.2]
  · have hp : pos.card ≤ e + 1 := by
      exact Finset.card_image_le.trans (by simp)
    have ht := Finset.card_le_card hsub
    simp only [T, Finset.card_disjSum, Finset.card_univ, label_card, Finset.card_empty,
      Fintype.card_fin, Nat.mul_assoc] at ht
    have hmul : d * (m - 1) + d = d * m := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
    rw [common_size, K, Nat.mul_add, Nat.mul_one]
    omega

end
end Lumii.Localize.Tilt
