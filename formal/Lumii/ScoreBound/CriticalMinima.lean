import Lumii.ScoreBound.BinaryCritical
import Lumii.ScoreBound.RealCritical
import Lumii.ScoreBound.PairScores
import Lumii.ScoreBound.Ratio

/-! Exact score counts at and above the critical approximation factor. -/

namespace Lumii.ScoreBound

/-- Every preserving family needs at least `k` scores, and a linear family
of exactly that size suffices. -/
def MinimumAt {D m : ℕ} (dom : (Label D m → ℝ) → Prop) (a : ℝ) (k : ℕ) : Prop :=
  (∀ F : Finset (Score (Label D m)), (∀ f ∈ F, Preserves f) → Achieves dom a F → k ≤ F.card) ∧
  ∃ F : Finset (Score (Label D m)), F.card = k ∧
    (∀ f ∈ F, ∃ g : (Label D m → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
    (∀ f ∈ F, Preserves f) ∧ Achieves dom a F

private theorem minimum_of_bounds {D m : ℕ} {dom : (Label D m → ℝ) → Prop} {a : ℝ} {k : ℕ}
    (lower : ∀ F : Finset (Score (Label D m)), (∀ f ∈ F, Preserves f) →
      Achieves dom a F → k ≤ F.card)
    (F : Finset (Score (Label D m))) (hcard : F.card ≤ k)
    (hlin : ∀ f ∈ F, ∃ g : (Label D m → ℝ) →ₗ[ℝ] ℝ, f = ⇑g)
    (hpres : ∀ f ∈ F, Preserves f) (hach : Achieves dom a F) :
    MinimumAt dom a k :=
  ⟨lower, F, le_antisymm hcard (lower F hpres hach), hlin, hpres, hach⟩

private theorem full_forms {D m : ℕ} (hD : 0 < D) (hm : 0 < m) {a : ℝ} (ha : a ≤ 1) :
    ∃ F : Finset (Score (Label D m)), F.card ≤ m ^ D ∧
      (∀ f ∈ F, ∃ g : (Label D m → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
      (∀ f ∈ F, Preserves f) ∧ Achieves (fun w => ∀ i, 0 ≤ w i) a F ∧
      Achieves bits a F := by
  have hr : a ≤ ((D : ℝ) + D) / (2 * D) := by
    rw [← two_mul, div_self (by positivity : 2 * (D : ℝ) ≠ 0)]
    exact ha
  simpa only [Nat.choose_self, one_mul] using approximation_forms hD hm (le_refl D) hr

theorem critical_minima {D m : ℕ} (hD : 0 < D) (hm : 0 < m) :
    MinimumAt (D := D) (m := m) (fun w => ∀ i, 0 ≤ w i) (critical D) (m ^ D) ∧
    MinimumAt (D := D) (m := m) bits (critical D) (m ^ D - (m - 2) ^ D / 2) := by
  constructor
  · obtain ⟨F, hcard, hlin, hpres, hreal, _⟩ := full_forms hD hm (critical_bounds hD).2.le
    exact minimum_of_bounds (real_critical hD hm) F hcard hlin hpres hreal
  · obtain ⟨F, hcard, hform, hbits⟩ := pair_scores hD hm
    have hlin : ∀ f ∈ F, ∃ g : (Label D m → ℝ) →ₗ[ℝ] ℝ, f = ⇑g := by
      intro f hf
      obtain ⟨b, c, rfl⟩ := hform f hf
      exact average_linear b c
    refine minimum_of_bounds (binary_critical hD hm) F hcard hlin ?_ hbits
    intro f hf
    obtain ⟨g, rfl⟩ := hlin f hf
    simpa only [add_zero] using affine g 0

theorem above_critical {D m : ℕ} (hD : 0 < D) (hm : 0 < m) {a : ℝ}
    (ha : critical D < a) (ha1 : a ≤ 1) :
    MinimumAt (D := D) (m := m) (fun w => ∀ i, 0 ≤ w i) a (m ^ D) ∧
    MinimumAt (D := D) (m := m) bits a (m ^ D) := by
  have hstep := mul_lt_mul_of_pos_left ha (show 0 < 2 * (D : ℝ) by positivity)
  rw [critical_mul hD] at hstep
  have hnear : 4 * (D : ℝ) - 1 < 4 * D * a := by linarith only [hstep]
  obtain ⟨F, hcard, hlin, hpres, hreal, hbits⟩ := full_forms hD hm ha1
  refine ⟨minimum_of_bounds ?_ F hcard hlin hpres hreal,
    minimum_of_bounds (near_exact hD hm hnear) F hcard hlin hpres hbits⟩
  intro G hg hach
  exact near_exact hD hm hnear G hg fun w hw => hach w (bits_nonneg hw)

end Lumii.ScoreBound
