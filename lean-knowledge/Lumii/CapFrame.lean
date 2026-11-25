import Lumii.StereographicCaps

/-! The two finite scans used in the coordinate construction. -/
namespace Lumii.SphereChart
open scoped InnerProductSpace
noncomputable section

private def above {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  1 + (insert 0 (Finset.univ.image f)).max' (by simp)

private lemma lt_above {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) : f i < above f := by
  have h : f i ≤ (insert 0 (Finset.univ.image f)).max' (by simp) := by
    apply Finset.le_max'
    simp
  simp only [above]
  linarith

private def verticalBound {ι : Type*} (a : ι → Space) (b : ι → ℝ) (i : ι) : ℝ :=
  if |b i| < ‖a i‖ ∧ a i 2 = b i ∧ a i 1 = 0 then b i / a i 0 else 0

private def scanX {ι : Type*} [Fintype ι] (a : ι → Space) (b : ι → ℝ) : ℝ :=
  above (verticalBound a b)

private def heightBound {ι : Type*} (a : ι → Space) (b : ι → ℝ) (x : ℝ) (i : ι) : ℝ :=
  if |b i| < ‖a i‖ then
    if a i 2 ≠ b i then (circleCenter (a i) (b i)) 1 + 1 + radiusSq (a i) (b i)
    else if a i 1 ≠ 0 then (b i - a i 0 * x) / a i 1 else 0
  else 0

private def scanY {ι : Type*} [Fintype ι] (a : ι → Space) (b : ι → ℝ) (x : ℝ) : ℝ :=
  above (heightBound a b x)

private def scanPoint {ι : Type*} [Fintype ι] (a : ι → Space) (b : ι → ℝ) : Plane :=
  let x := scanX a b
  WithLp.toLp 2 ![x, scanY a b x]

/-- North when admissible; otherwise the lift of the two-scan point. -/
def chosenPole {ι : Type*} [Fintype ι] (a : ι → Space) (b : ι → ℝ) : Space :=
  if ∀ i, |b i| < ‖a i‖ → a i 2 ≠ b i then north else lift (scanPoint a b)

private lemma pole_unit {ι : Type*} [Fintype ι] (a : ι → Space) (b : ι → ℝ) :
    ‖chosenPole a b‖ = 1 := by
  unfold chosenPole
  split <;> simp [norm_north, norm_lift]

private lemma scanPoint_off {ι : Type*} [Fintype ι] (a : ι → Space) (b : ι → ℝ)
    (i : ι) (hr : |b i| < ‖a i‖) : ⟪a i, lift (scanPoint a b)⟫_ℝ ≠ b i := by
  intro he
  have hq := cap_residual_mul (a i) (b i) (scanPoint a b)
  rw [he] at hq
  simp only [sub_self, zero_mul] at hq
  by_cases hk : a i 2 = b i
  · have hn := transverse_ne_zero (a i) (b i) hk hr
    by_cases hv : a i 1 = 0
    · have ha0 : a i 0 ≠ 0 := hn.resolve_right (by simp [hv])
      have hx := lt_above (verticalBound a b) i
      simp [verticalBound, hr, hk, hv] at hx
      change b i / a i 0 < scanX a b at hx
      simp [quadratic, scanPoint, hk, hv] at hq
      have heq : scanX a b = b i / a i 0 := by
        apply (eq_div_iff ha0).2
        nlinarith [hq]
      linarith
    · have hy := lt_above (heightBound a b (scanX a b)) i
      simp [heightBound, hr, hk, hv] at hy
      change (b i - a i 0 * scanX a b) / a i 1 < scanY a b (scanX a b) at hy
      simp [quadratic, scanPoint, hk] at hq
      have heq : scanY a b (scanX a b) = (b i - a i 0 * scanX a b) / a i 1 := by
        apply (eq_div_iff hv).2
        nlinarith [hq]
      linarith
  · have hy := lt_above (heightBound a b (scanX a b)) i
    simp [heightBound, hr, hk] at hy
    change (circleCenter (a i) (b i)) 1 + 1 + radiusSq (a i) (b i) < scanY a b (scanX a b) at hy
    have hq' := quadratic_factor (a i) (b i) hk (scanPoint a b)
    rw [← hq] at hq'
    have hd : ‖scanPoint a b - circleCenter (a i) (b i)‖ ^ 2 = radiusSq (a i) (b i) := by
      have hne : a i 2 - b i ≠ 0 := sub_ne_zero.mpr hk
      exact sub_eq_zero.mp ((mul_eq_zero.mp hq').resolve_left hne)
    rw [norm_sq_plane] at hd
    simp [scanPoint, PiLp.sub_apply] at hd
    have hrpos := radiusSq_pos (a i) (b i) hr hk
    nlinarith [sq_nonneg (scanX a b - (circleCenter (a i) (b i)) 0),
      sq_nonneg (scanY a b (scanX a b) - (circleCenter (a i) (b i)) 1 - 1)]

private lemma pole_off {ι : Type*} [Fintype ι] (a : ι → Space) (b : ι → ℝ)
    (i : ι) (hr : |b i| < ‖a i‖) : ⟪a i, chosenPole a b⟫_ℝ ≠ b i := by
  unfold chosenPole
  split
  · rename_i h
    simpa [inner_north] using h i hr
  · exact scanPoint_off a b i hr

/-- Reflection taking the explicitly selected pole to north. -/
def chosenFrame {ι : Type*} [Fintype ι] (a : ι → Space) (b : ι → ℝ) : Space ≃ₗᵢ[ℝ] Space :=
  (ℝ ∙ (chosenPole a b - north))ᗮ.reflection

/-- The last coordinate after reflection is the original inner product with the pole. -/
theorem chosenFrame_last {ι : Type*} [Fintype ι] (a : ι → Space) (b : ι → ℝ)
    (x : Space) : (chosenFrame a b x) 2 = ⟪x, chosenPole a b⟫_ℝ := by
  have h : chosenFrame a b (chosenPole a b) = north :=
    Submodule.reflection_sub ((pole_unit a b).trans norm_north.symm)
  rw [← inner_north, ← h, (chosenFrame a b).inner_map_map]

theorem chosenFrame_off {ι : Type*} [Fintype ι] (a : ι → Space) (b : ι → ℝ) :
    ∀ i, |b i| < ‖a i‖ → (chosenFrame a b (a i)) 2 ≠ b i := by
  intro i hr
  rw [chosenFrame_last]
  exact pole_off a b i hr

theorem exists_admissible_frame {ι : Type*} [Fintype ι] (a : ι → Space) (b : ι → ℝ) :
    ∃ e : Space ≃ₗᵢ[ℝ] Space, ∀ i, |b i| < ‖a i‖ → (e (a i)) 2 ≠ b i :=
  ⟨chosenFrame a b, chosenFrame_off a b⟩

end
end Lumii.SphereChart
