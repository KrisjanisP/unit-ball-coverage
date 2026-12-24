import Lumii.Localize.CostCap
import Lumii.Localize.CostFrontier

open scoped InnerProductSpace

namespace Lumii.Localize.Profile

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def peak (c pole : E) := by
  classical
  exact if c = 0 then pole else NormedSpace.normalize c

theorem peak_spec (c pole : E) (hp : ‖pole‖ = 1) :
    ‖peak c pole‖ = 1 ∧ ∀ x : E, ‖x‖ = 1 → ⟪c, x⟫_ℝ ≤ ⟪c, peak c pole⟫_ℝ := by
  by_cases hc : c = 0
  · simp [peak, hc, hp]
  rw [peak, ite_eq_right hc]
  refine ⟨NormedSpace.norm_normalize hc, fun x hx => ?_⟩
  rw [NormedSpace.normalize, real_inner_smul_right, real_inner_self_eq_norm_sq,
    pow_two, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hc)]
  simpa [hx] using (le_abs_self _).trans (abs_real_inner_le_norm c x)

variable [FiniteDimensional ℝ E] [Fintype ι]

private theorem objective_cap_connected (hd : 2 ≤ Module.finrank ℝ E) (c x : E) :
    IsPreconnected {u : E | ‖u‖ = 1 ∧ ⟪c, x⟫_ℝ ≤ ⟪c, u⟫_ℝ} := by
  by_cases hc : c = 0
  · simpa [hc, Metric.sphere] using
      isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank hd) (0 : E) 1
  have hpos : 0 < ‖c‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hc)
  simpa only [NormedSpace.normalize, real_inner_smul_left, mul_le_mul_iff_right₀ hpos]
    using cap_connected hd (NormedSpace.normalize c) (NormedSpace.norm_normalize hc)
      (‖c‖⁻¹ * ⟪c, x⟫_ℝ)

theorem cap_boundary (hd : 2 ≤ Module.finrank ℝ E) (a : ι → E) (b : ι → ℝ)
    (c pole x : E) (hp : ‖pole‖ = 1) (hx : ‖x‖ = 1) :
    (∀ i, b i ≤ ⟪a i, x⟫_ℝ → b i ≤ ⟪a i, peak c pole⟫_ℝ) ∨
      ∃ (i : ι) (y : E), a i ≠ 0 ∧ -‖a i‖ < b i ∧ b i ≤ ‖a i‖ ∧ ‖y‖ = 1 ∧
        ⟪a i, y⟫_ℝ = b i ∧ ⟪c, x⟫_ℝ ≤ ⟪c, y⟫_ℝ ∧
        (∀ j, b j ≤ ⟪a j, x⟫_ℝ → b j ≤ ⟪a j, y⟫_ℝ) := by
  obtain ⟨hz, hmax⟩ := peak_spec c pole hp
  have hcont (i : ι) : Continuous (fun u => ⟪a i, u⟫_ℝ) := continuous_const.inner continuous_id
  rcases to_boundary _ (objective_cap_connected hd c x) (fun i => {u | b i ≤ ⟪a i, u⟫_ℝ})
      (fun i => isClosed_le continuous_const (hcont i)) x (peak c pole)
      ⟨hx, le_rfl⟩ ⟨hz, hmax x hx⟩ with
    h | ⟨i, y, ⟨hy, hcost⟩, ⟨u, ⟨hu, _⟩, hmiss⟩, hf, hkeep⟩
  · exact Or.inl h
  · have heq : ⟪a i, y⟫_ℝ = b i :=
      Eq.symm (frontier_le_subset_eq continuous_const (hcont i) hf)
    have hlo : -‖a i‖ < b i := by
      apply lt_of_le_of_lt _ (lt_of_not_ge hmiss)
      simpa [hu] using (abs_le.mp (abs_real_inner_le_norm (a i) u)).1
    have hhi : b i ≤ ‖a i‖ := by
      simpa [hy, heq] using (abs_le.mp (abs_real_inner_le_norm (a i) y)).2
    refine Or.inr ⟨i, y, ?_, hlo, hhi, hy, heq, hcost, hkeep⟩
    intro ha
    simpa [ha] using hlo.trans_le hhi

end Lumii.Localize.Profile
