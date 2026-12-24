import Lumii.ScoreBound.Endpoint

/-! The endpoint construction consists of genuine linear forms and works
on both domains for every smaller approximation factor. -/

namespace Lumii.ScoreBound

/-- Both approximation constructions use averages of two pattern sums. -/
theorem average_linear {D m : ℕ} (b c : Choice D m) :
    ∃ g : (Label D m → ℝ) →ₗ[ℝ] ℝ,
      (fun w => (prize (pattern b) w + prize (pattern c) w) / 2) = ⇑g := by
  let g : (Label D m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => (prize (pattern b) w + prize (pattern c) w) / 2
      map_add' := fun u v => by
        simp only [prize, Pi.add_apply, Finset.sum_add_distrib]
        ring
      map_smul' := fun k u => by
        simp only [prize, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum]
        ring }
  exact ⟨g, rfl⟩

theorem approximation_forms {D m r : ℕ} (hD : 0 < D) (hm : 0 < m) (hr : r ≤ D)
    {a : ℝ} (ha : a ≤ ((D : ℝ) + r) / (2 * D)) :
    ∃ F : Finset (Score (Label D m)),
      F.card ≤ D.choose r * m ^ r ∧
      (∀ f ∈ F, ∃ g : (Label D m → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
      (∀ f ∈ F, Preserves f) ∧
      Achieves (fun w => ∀ i, 0 ≤ w i) a F ∧
      Achieves bits a F := by
  obtain ⟨F, hcard, hform, hach⟩ := approximation_upper hD hm hr
  have hlin : ∀ f ∈ F, ∃ g : (Label D m → ℝ) →ₗ[ℝ] ℝ, f = ⇑g := by
    intro f hf
    obtain ⟨b, c, rfl⟩ := hform f hf
    exact average_linear b c
  have hpres : ∀ f ∈ F, Preserves f := by
    intro f hf
    obtain ⟨g, rfl⟩ := hlin f hf
    simpa only [add_zero] using affine g 0
  have hach_a : Achieves (fun w => ∀ i, 0 ≤ w i) a F := by
    intro w hw
    obtain ⟨hub, hlb⟩ := hach w hw
    refine ⟨hub, fun x => ?_⟩
    obtain ⟨f, hf, hle⟩ := hlb x
    have hp : 0 ≤ prize (captured site x) w := Finset.sum_nonneg fun i _ => hw i
    exact ⟨f, hf, (mul_le_mul_of_nonneg_right ha hp).trans hle⟩
  exact ⟨F, hcard, hlin, hpres, hach_a, fun w hw => hach_a w (bits_nonneg hw)⟩

end Lumii.ScoreBound
