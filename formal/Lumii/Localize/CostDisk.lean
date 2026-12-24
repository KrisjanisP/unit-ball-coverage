import Lumii.Localize.CostRim
import Lumii.Reduction.Placement

open scoped InnerProductSpace
open Lumii.Reduction Lumii.SphereChart

namespace Lumii.Localize.Profile

theorem sphere_distance {d : ℕ} (p z : Vec d) (r : ℝ) {x : Vec d} (hx : ‖x‖ = 1) :
    dist (atSphere p r x) z ^ 2 = ‖z - p‖ ^ 2 + r ^ 2 - ⟪(2 * r) • (z - p), x⟫_ℝ := by
  rw [dist_comm, dist_eq_norm, atSphere, sub_add_eq_sub_sub, norm_sub_sq_real,
    real_inner_smul_right, real_inner_smul_left, norm_smul, hx, mul_one, Real.norm_eq_abs,
    sq_abs]
  ring

noncomputable def diskPeak (p : Plane) (r : ℝ) (z : Plane) :=
  atSphere p r (peak ((2 * r) • (z - p)) axis)

theorem diskPeak_zero (p z : Plane) : diskPeak p 0 z = p := by
  simp [diskPeak, atSphere]

private theorem sphere_hit {d : ℕ} (q : Vec d) (ρ : ℝ) (p : Vec d) (s : Bool)
    {r : ℝ} (hr : 0 ≤ r) {x : Vec d} (hx : ‖x‖ = 1) :
    ballHit p r s (atSphere q ρ x) ↔ ballThreshold q ρ p r s ≤ ⟪ballNormal q ρ p s, x⟫_ℝ := by
  cases s <;> simp only [ballHit, ballNormal, ballThreshold, Bool.false_eq_true, ↓reduceIte]
  · rw [← sq_le_sq₀ hr dist_nonneg, sphere_distance q p ρ hx, inner_neg_left, neg_le_neg_iff,
      le_sub_comm]
  · rw [← sq_le_sq₀ dist_nonneg hr, sphere_distance q p ρ hx, sub_le_comm]

theorem disk_descent {ι : Type} [Fintype ι] (p : ι → Plane) (r : ι → ℝ) (s : ι → Bool)
    (z x : Plane) (hr : ∀ i, 0 ≤ r i) :
    ∃ y : Plane, dist y z ^ 2 ≤ dist x z ^ 2 ∧
      (∀ j, ballHit (p j) (r j) (s j) x → ballHit (p j) (r j) (s j) y) ∧
      (y = z ∨ (∃ i, y = diskPeak (p i) (r i) z) ∨
        ∃ i j, p i ≠ p j ∧ dist y (p i) = r i ∧ dist y (p j) = r j) := by
  rcases ball_boundary p r s x z with h | ⟨i, w, hw, hi, hkeep⟩
  · exact ⟨z, by simp, h, Or.inl rfl⟩
  obtain ⟨u, hu, rfl⟩ := atSphere_onto hi
  let c := (2 * r i) • (z - p i)
  have lift (v : Plane) (hv : ‖v‖ = 1) (hc : ⟪c, u⟫_ℝ ≤ ⟪c, v⟫_ℝ)
      (hk : ∀ j, anchorB p r s i j ≤ ⟪anchorA p r s i j, u⟫_ℝ →
        anchorB p r s i j ≤ ⟪anchorA p r s i j, v⟫_ℝ) :
      dist (atSphere (p i) (r i) v) z ^ 2 ≤ dist x z ^ 2 ∧
      ∀ j, ballHit (p j) (r j) (s j) x →
        ballHit (p j) (r j) (s j) (atSphere (p i) (r i) v) := by
    constructor
    · refine le_trans ?_ ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr hw)
      rw [sphere_distance _ _ _ hv, sphere_distance _ _ _ hu]
      exact sub_le_sub_left hc _
    · intro j hj
      exact (sphere_hit _ _ _ _ (hr j) hv).mpr
        (hk j ((sphere_hit _ _ _ _ (hr j) hu).mp (hkeep j hj)))
  have hd : 2 ≤ Module.finrank ℝ (Vec 2) := by simp [Vec]
  rcases cap_boundary hd (anchorA p r s i) (anchorB p r s i) c axis u axis_unit hu with
    hk | ⟨j, v, ha, _, _, hv, he, hc, hk⟩
  · obtain ⟨hv, hmax⟩ := peak_spec c axis axis_unit
    obtain ⟨hcost, hits⟩ := lift _ hv (hmax u hu) hk
    exact ⟨_, hcost, hits, Or.inr (Or.inl ⟨i, rfl⟩)⟩
  · obtain ⟨hcost, hits⟩ := lift v hv hc hk
    refine ⟨_, hcost, hits, Or.inr (Or.inr ⟨i, j, ?_, ?_, ?_⟩)⟩
    · intro h
      apply ha
      simp [anchorA, ballNormal, h]
    · rw [dist_eq_norm, atSphere, add_sub_cancel_left, norm_smul, hv, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (hr i)]
    · rw [← sq_eq_sq₀ dist_nonneg (hr j), sphere_distance _ _ _ hv]
      cases hs : s j <;> simp only [anchorA, anchorB, ballNormal, ballThreshold, hs,
        Bool.false_eq_true, ↓reduceIte, inner_neg_left, neg_inj] at he <;> rw [he, sub_sub_cancel]

end Lumii.Localize.Profile
