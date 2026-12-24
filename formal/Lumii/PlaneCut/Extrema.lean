import Lumii.PlaneCut.Cells

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut
noncomputable section

/-- A positive-radius circle meets an open preconnected region exactly when
its squared distance takes values on both sides of the radius in its closure. -/
theorem conflicts_iff_closure_straddles {F : Finset (Plane × ℝ)} {T : Set Plane}
    {k : Plane × ℝ} (hk : k ∈ F) (hp : 0 < k.2)
    (ho : IsOpen T) (hc : IsPreconnected T) :
    k ∈ conflicts F T ↔
      (∃ x ∈ closure T, ‖x - k.1‖ ^ 2 < k.2) ∧
      (∃ y ∈ closure T, k.2 < ‖y - k.1‖ ^ 2) := by
  classical
  let r := Real.sqrt k.2
  have hr : 0 < r := Real.sqrt_pos.2 hp
  have hrsq : r ^ 2 = k.2 := Real.sq_sqrt (le_of_lt hp)
  have hcont : Continuous (fun x : Plane => ‖x - k.1‖ ^ 2) :=
    (continuous_id.sub continuous_const).norm.pow 2
  constructor
  · intro hm
    obtain ⟨_, z, hz, he⟩ := Finset.mem_filter.mp hm
    have hnorm : ‖z - k.1‖ = r := by
      have hn := norm_nonneg (z - k.1)
      nlinarith
    have hball : z ∈ closure (Metric.ball k.1 r) := by
      rw [closure_ball k.1 (ne_of_gt hr)]
      simp [Metric.mem_closedBall, dist_eq_norm, hnorm]
    have hsphere : z ∈ Metric.sphere k.1 r := by
      simp [hnorm]
    have hfront : z ∈ frontier (Metric.closedBall k.1 r) := by
      rw [frontier_closedBall k.1 (ne_of_gt hr)]
      exact hsphere
    have hext : z ∈ closure (Metric.closedBall k.1 r)ᶜ := by
      apply frontier_subset_closure
      rwa [frontier_compl]
    obtain ⟨x, hxt, hxb⟩ := (mem_closure_iff.mp hball) T ho hz
    obtain ⟨y, hyt, hyb⟩ := (mem_closure_iff.mp hext) T ho hz
    have hxn : ‖x - k.1‖ < r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hxb
    have hyn : r < ‖y - k.1‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hyb
    have hxnn := norm_nonneg (x - k.1)
    have hynn := norm_nonneg (y - k.1)
    refine ⟨⟨x, subset_closure hxt, ?_⟩, ⟨y, subset_closure hyt, ?_⟩⟩ <;> nlinarith
  · rintro ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩
    have hol : IsOpen {z : Plane | ‖z - k.1‖ ^ 2 < k.2} :=
      isOpen_lt hcont continuous_const
    have hor : IsOpen {z : Plane | k.2 < ‖z - k.1‖ ^ 2} :=
      isOpen_lt continuous_const hcont
    obtain ⟨a, ha, hat⟩ := (mem_closure_iff.mp hx) _ hol hxl
    obtain ⟨b, hb, hbt⟩ := (mem_closure_iff.mp hy) _ hor hyl
    obtain ⟨z, hzt, hze⟩ :=
      hc.intermediate_value₂ hat hbt hcont.continuousOn continuousOn_const
        (le_of_lt ha) (le_of_lt hb)
    exact Finset.mem_filter.mpr ⟨hk, ⟨z, hzt, hze⟩⟩

/-- If finite samples include minimizers and maximizers on the closure, strict
side tests on those samples characterize conflict. -/
theorem conflicts_iff_sample_straddles {F : Finset (Plane × ℝ)} {T : Set Plane}
    {k : Plane × ℝ} (hk : k ∈ F) (hp : 0 < k.2)
    (ho : IsOpen T) (hc : IsPreconnected T) (S : Finset Plane)
    (hS : ∀ x ∈ S, x ∈ closure T)
    (hmin : ∃ a ∈ S, ∀ x ∈ closure T, ‖a - k.1‖ ^ 2 ≤ ‖x - k.1‖ ^ 2)
    (hmax : ∃ b ∈ S, ∀ x ∈ closure T, ‖x - k.1‖ ^ 2 ≤ ‖b - k.1‖ ^ 2) :
    k ∈ conflicts F T ↔
      (∃ x ∈ S, ‖x - k.1‖ ^ 2 < k.2) ∧
      (∃ y ∈ S, k.2 < ‖y - k.1‖ ^ 2) := by
  rw [conflicts_iff_closure_straddles hk hp ho hc]
  constructor
  · rintro ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩
    obtain ⟨a, ha, hamin⟩ := hmin
    obtain ⟨b, hb, hbmax⟩ := hmax
    exact ⟨⟨a, ha, lt_of_le_of_lt (hamin x hx) hxl⟩,
      ⟨b, hb, lt_of_lt_of_le hyl (hbmax y hy)⟩⟩
  · rintro ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩
    exact ⟨⟨x, hS x hx, hxl⟩, ⟨y, hS y hy, hyl⟩⟩

end
end Lumii.PlaneCut
