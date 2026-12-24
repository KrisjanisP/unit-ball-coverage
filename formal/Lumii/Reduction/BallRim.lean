import Lumii.Reduction.Rim
import Lumii.Reduction.Frontier

/-! Closed ball tests restricted to a sphere and cap tests restricted to a rim. -/
namespace Lumii.Reduction
open scoped InnerProductSpace
open SphereDepth
noncomputable section

variable {d : ℕ} {ι : Type} [Fintype ι]

def atSphere (q : Vec d) (ρ : ℝ) (x : Vec d) := q + ρ • x

def ballNormal (q : Vec d) (ρ : ℝ) (p : Vec d) (s : Bool) : Vec d :=
  let a := (2 * ρ) • (p - q)
  if s then a else -a

def ballThreshold (q : Vec d) (ρ : ℝ) (p : Vec d) (r : ℝ) (s : Bool) : ℝ :=
  let b := ‖p - q‖ ^ 2 + ρ ^ 2 - r ^ 2
  if s then b else -b

theorem atSphere_onto {q y : Vec (d + 1)} {ρ : ℝ} (hy : dist y q = ρ) :
    ∃ x : Vec (d + 1), ‖x‖ = 1 ∧ atSphere q ρ x = y := by
  rw [← hy, dist_eq_norm]
  by_cases h : y = q
  · exact ⟨axis, axis_unit, by simp [atSphere, h]⟩
  · have hne := sub_ne_zero.mpr h
    refine ⟨tip (y - q), norm_tip hne, ?_⟩
    rw [atSphere, tip, smul_inv_smul₀ (norm_ne_zero_iff.mpr hne), add_comm q, sub_add_cancel]

private lemma ballHit_atSphere (q : Vec d) (ρ : ℝ) (p : Vec d) (s : Bool)
    {r : ℝ} (hr : 0 ≤ r) {x : Vec d} (hx : ‖x‖ = 1) :
    ballHit p r s (atSphere q ρ x) ↔ ballThreshold q ρ p r s ≤ ⟪ballNormal q ρ p s, x⟫_ℝ := by
  have hdist : dist (atSphere q ρ x) p ^ 2 =
      ‖p - q‖ ^ 2 + ρ ^ 2 - ⟪(2 * ρ) • (p - q), x⟫_ℝ := by
    rw [dist_comm, dist_eq_norm, atSphere, sub_add_eq_sub_sub, norm_sub_sq_real,
      real_inner_smul_right, real_inner_smul_left, norm_smul, hx, mul_one, Real.norm_eq_abs,
      sq_abs]
    ring
  cases s <;> simp only [ballHit, ballNormal, ballThreshold, Bool.false_eq_true, ↓reduceIte]
  · rw [← sq_le_sq₀ hr dist_nonneg, hdist, inner_neg_left, neg_le_neg_iff, le_sub_comm]
  · rw [← sq_le_sq₀ dist_nonneg hr, hdist, sub_le_comm]

theorem balls_atSphere (q : Vec d) (ρ : ℝ) (p : ι → Vec d) (r : ι → ℝ) (s : ι → Bool)
    (w : ι → ℝ) (hr : ∀ i, 0 ≤ r i) {x : Vec d} (hx : ‖x‖ = 1) :
    balls p r s w (atSphere q ρ x) = caps (fun i => ballNormal q ρ (p i) (s i))
      (fun i => ballThreshold q ρ (p i) (r i) (s i)) w x := by
  unfold balls caps
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ballHit_atSphere q ρ (p i) (s i) (hr i) hx]

theorem caps_atRim (a : Vec (d + 1)) (b : ℝ) (c : ι → Vec (d + 1)) (β w : ι → ℝ)
    (x : Vec d) : caps c β w (rim a b x) = caps (fun i => down a b (c i))
      (fun i => shiftBound a b (c i) (β i)) w x := by
  simp only [caps, rim_test]

end
end Lumii.Reduction
