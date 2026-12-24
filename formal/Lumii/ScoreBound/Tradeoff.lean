import Lumii.ScoreBound.Cover
import Lumii.ScoreBound.Exponent

/-! One positive lower-bound constant works for every grid size.
The same linear upper construction works on both weight domains. -/

namespace Lumii.ScoreBound

theorem tradeoff (D : ℕ) (hD : 0 < D) (a : ℝ) (ha : a ≤ 1) :
    let r := exponent D a
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ), 0 < m →
      (∀ F : Finset (Score (Label D m)), (∀ f ∈ F, Preserves f) →
        (Achieves bits a F ∨ Achieves (fun w => ∀ i, 0 ≤ w i) a F) →
        c * (m : ℝ) ^ r ≤ (F.card : ℝ)) ∧
      ∃ F : Finset (Score (Label D m)), F.card ≤ D.choose r * m ^ r ∧
        (∀ f ∈ F, ∃ g : (Label D m → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
        (∀ f ∈ F, Preserves f) ∧ Achieves (fun w => ∀ i, 0 ≤ w i) a F ∧
        Achieves bits a F := by
  dsimp only
  have hspec := exponent_spec hD ha
  dsimp only at hspec
  obtain ⟨hr, hupper, hpos, _⟩ := hspec
  generalize exponent D a = r at hr hupper hpos ⊢
  have to_bits : ∀ {m : ℕ} {F : Finset (Score (Label D m))},
      (Achieves bits a F ∨ Achieves (fun w => ∀ i, 0 ≤ w i) a F) →
      Achieves bits a F := by
    intro m F h
    rcases h with hbits | hnonneg
    · exact hbits
    · exact fun w hw => hnonneg w (bits_nonneg hw)
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · refine ⟨1, one_pos, fun m hm => ⟨fun F _ h => ?_, approximation_forms hD hm hr hupper⟩⟩
    obtain ⟨f, hfF, _⟩ := (to_bits h 0 (fun _ => Or.inl rfl)).2 0
    have hcard : (1 : ℝ) ≤ (F.card : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨f, hfF⟩)
    rwa [pow_zero, one_mul]
  · have hnum : 0 < 2 * D * a - D - r + 1 := hpos hrpos
    have hch : (0 : ℝ) < (D.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
    refine ⟨(2 * D * a - D - r + 1) / (D.choose r : ℝ), div_pos hnum hch,
      fun m hm => ⟨fun F hf h => ?_, approximation_forms hD hm hr hupper⟩⟩
    have hlow := approximation_lower hD hm hrpos hr hnum F hf (to_bits h)
    rw [div_mul_eq_mul_div, div_le_iff₀ hch, mul_comm (F.card : ℝ)]
    exact hlow

end Lumii.ScoreBound
