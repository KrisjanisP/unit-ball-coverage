import Lumii.Localize.CostRim
import Lumii.Reduction.Placement

open scoped InnerProductSpace
open Lumii.Reduction Lumii.SphereChart Lumii.SphereDepth

namespace Lumii.Localize.Profile
noncomputable section

variable {d : ℕ}

theorem rim_inner (a : Vec (d+1)) (b : ℝ) (c : Vec (d+1)) (x : Vec d) :
    ⟪c, rim a b x⟫_ℝ = b / ‖a‖ * ⟪c, tip a⟫_ℝ + ⟪down a b c, x⟫_ℝ := by
  have test (β : ℝ) := rim_test a b c β x
  simp only [shiftBound, sub_le_iff_le_add'] at test
  exact le_antisymm ((test _).mp le_rfl) ((test _).mpr le_rfl)

def rimPeak (a : Space) (b : ℝ) (c : Space) : Space :=
  rim a b (peak (down a b c) axis)

theorem rimPeak_unit {a : Space} {b : ℝ} (h : eligible a b) (c : Space) :
    ‖rimPeak a b c‖ = 1 :=
  rim_unit h.1 h.2 (peak_spec (down a b c) axis axis_unit).1

theorem circle_descent {ι : Type} [Fintype ι] (a : ι → Space) (b : ι → ℝ)
    (c : Space) (i : ι) (hi : eligible (a i) (b i)) {x : Space} (hx : ‖x‖ = 1)
    (he : ⟪a i, x⟫_ℝ = b i) :
    ∃ y : Space, ‖y‖ = 1 ∧ ⟪c, x⟫_ℝ ≤ ⟪c, y⟫_ℝ ∧
      (∀ j, b j ≤ ⟪a j, x⟫_ℝ → b j ≤ ⟪a j, y⟫_ℝ) ∧
      (y = rimPeak (a i) (b i) c ∨
        ∃ j, ⟪a i, y⟫_ℝ = b i ∧ ⟪a j, y⟫_ℝ = b j ∧
          ∃ u : Space, ‖u‖ = 1 ∧ ⟪a i, u⟫_ℝ = b i ∧ ⟪a j, u⟫_ℝ < b j) := by
  obtain ⟨z, hz, rfl⟩ := rim_onto (d := 2) (by decide) hi.1 hi.2 hx he
  have cost (v : Vec 2)
      (h : ⟪down (a i) (b i) c, z⟫_ℝ ≤ ⟪down (a i) (b i) c, v⟫_ℝ) :
      ⟪c, rim (a i) (b i) z⟫_ℝ ≤ ⟪c, rim (a i) (b i) v⟫_ℝ := by
    rw [rim_inner, rim_inner]
    exact add_le_add_right h _
  have keep (v : Vec 2) (h : ∀ j, restrictB a b i j ≤ ⟪restrictA a b i j, z⟫_ℝ →
      restrictB a b i j ≤ ⟪restrictA a b i j, v⟫_ℝ) :
      ∀ j, b j ≤ ⟪a j, rim (a i) (b i) z⟫_ℝ → b j ≤ ⟪a j, rim (a i) (b i) v⟫_ℝ := by
    intro j
    rw [rim_test, rim_test]
    exact h j
  have hd : 2 ≤ Module.finrank ℝ (Vec 2) := by simp [Vec]
  rcases cap_boundary hd (restrictA a b i) (restrictB a b i) (down (a i) (b i) c)
      axis z axis_unit hz with h | ⟨j, v, hj, hlo, _, hv, heq, hc, hk⟩
  · have hmax := (peak_spec (down (a i) (b i) c) axis axis_unit).2 z hz
    exact ⟨rimPeak (a i) (b i) c, rimPeak_unit hi c, cost _ hmax, keep _ h, Or.inl rfl⟩
  · refine ⟨rim (a i) (b i) v, rim_unit hi.1 hi.2 hv, cost v hc, keep v hk,
      Or.inr ⟨j, rim_eq hi.1 hi.2 hv, ?_, ?_⟩⟩
    · rw [rim_inner]
      unfold restrictA restrictB shiftBound at heq
      exact eq_sub_iff_add_eq'.mp heq
    · have hu : ‖-tip (restrictA a b i j)‖ = 1 := by rw [norm_neg, norm_tip hj]
      refine ⟨rim (a i) (b i) (-tip (restrictA a b i j)), rim_unit hi.1 hi.2 hu,
        rim_eq hi.1 hi.2 hu, ?_⟩
      rw [← not_le, rim_test, not_le]
      change ⟪restrictA a b i j, -tip (restrictA a b i j)⟫_ℝ < restrictB a b i j
      rw [inner_neg_right, tip, real_inner_smul_right, real_inner_self_eq_norm_sq,
        pow_two, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hj)]
      exact hlo

end
end Lumii.Localize.Profile
