import Lumii.Reduction.BallRim
import Lumii.Reduction.CapBase

/-! Six unit sites force an exterior in every admissible common chart. -/

namespace MaxCover.ExteriorSpec
open Lumii.SphereChart Lumii.CapTransfer Lumii.Reduction
open scoped InnerProductSpace
noncomputable section

abbrev Label := Fin 3 × Bool

def site (i : Label) : Space :=
  EuclideanSpace.single i.1 (if i.2 then 1 else -1)

/-- Restrict the six closed unit balls to the unit sphere about the origin. -/
def a (i : Label) : Space := ballNormal 0 1 (site i) true
def b (i : Label) : ℝ := ballThreshold 0 1 (site i) 1 true

theorem six_sites : Fintype.card Label = 6 ∧ Function.Injective site ∧ ∀ i, ‖site i‖ = 1 := by
  refine ⟨by simp [Label], ?_, ?_⟩
  · rintro ⟨j,s⟩ ⟨k,t⟩ h
    have he := congrArg (fun x : Space => x j) h
    by_cases hj : j = k
    · subst k
      cases s <;> cases t <;> first | rfl | norm_num [site, EuclideanSpace.single] at he
    · cases s <;> norm_num [site, EuclideanSpace.single, hj] at he
  · rintro ⟨j,s⟩
    cases s <;> simp [site, EuclideanSpace.single]

private theorem coefficients (i : Label) : a i = (2 : ℝ) • site i ∧ b i = 1 := by
  simp [a, b, ballNormal, ballThreshold, six_sites.2.2 i]

theorem cap_test (i : Label) (u : Space) (hu : ‖u‖ = 1) :
    IsRegular a b i ∧ b i = 1 ∧
    ⟪a i, u⟫_ℝ = 2 * (if i.2 then u i.1 else -u i.1) ∧
    (ballHit (site i) 1 true (atSphere 0 1 u) ↔ b i ≤ ⟪a i, u⟫_ℝ) := by
  obtain ⟨ha,hb⟩ := coefficients i
  refine ⟨?_, hb, ?_, ?_⟩
  · change |b i| < ‖a i‖
    norm_num [ha, hb, norm_smul, six_sites.2.2 i]
  · rw [ha, real_inner_smul_left]
    cases hs : i.2 <;> simp [site, hs, EuclideanSpace.inner_single_left]
  · simp only [ballHit, atSphere, one_smul, zero_add, ↓reduceIte]
    rw [← sq_le_sq₀ dist_nonneg zero_le_one, dist_comm, dist_eq_norm, norm_sub_sq_real,
      six_sites.2.2 i, hu, ha, hb, real_inner_smul_left]
    constructor <;> intro h <;> linarith

theorem large_coordinate (u : Space) (hu : ‖u‖ = 1) : ∃ j, 1 / 2 < |u j| := by
  by_contra! h
  have hsq (j : Fin 3) : u j ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 (h j)
  have hs := norm_sq_space u
  rw [hu] at hs
  linarith [hsq 0, hsq 1, hsq 2]

/-- Even a pole on another rim lies strictly inside one of the six caps. -/
theorem strict_cap (u : Space) (hu : ‖u‖ = 1) :
    ∃ i, IsRegular a b i ∧ b i < ⟪a i, u⟫_ℝ ∧ dist u (site i) < 1 := by
  obtain ⟨j,hj⟩ := large_coordinate u hu
  obtain ⟨i,hi⟩ : ∃ i : Label, 1 / 2 < (if i.2 then u i.1 else -u i.1) := by
    rcases lt_abs.mp hj with hp | hn
    · exact ⟨(j,true), hp⟩
    · exact ⟨(j,false), hn⟩
  obtain ⟨hr,hb,he,_⟩ := cap_test i u hu
  have ht : b i < ⟪a i, u⟫_ℝ := by rw [he, hb]; linarith
  refine ⟨i,hr,ht,?_⟩
  rw [← sq_lt_sq₀ dist_nonneg zero_le_one, dist_comm, dist_eq_norm, norm_sub_sq_real,
    six_sites.2.2 i, hu]
  rw [(coefficients i).1, real_inner_smul_left, hb] at ht
  linarith

/-- The strict cap gives an exterior row whenever the chart avoids all regular rims. -/
theorem exterior (u : Space) (hu : ‖u‖ = 1) (e : Space ≃ₗᵢ[ℝ] Space) (he : e u = north)
    (hoff : ∀ i, IsRegular (fun j => e (a j)) b i → (e (a i)) 2 ≠ b i) :
    ∃ i, b i < (e (a i)) 2 ∧ (capChart (fun j => e (a j)) b hoff).outside i := by
  obtain ⟨i,hr,ht,_⟩ := strict_cap u hu
  have hk : b i < (e (a i)) 2 := by
    rw [← inner_north, ← he, e.inner_map_map]
    exact ht
  refine ⟨i,hk,?_,not_lt_of_ge hk.le⟩
  change |b i| < ‖e (a i)‖
  rw [e.norm_map]
  exact hr

/-- In particular, the reduction's own choice of frame produces an exterior. -/
theorem chosen_exterior :
    ∃ i, (capChart (fun j => chosenFrame a b (a j)) b (frame_off a b)).outside i := by
  let e := chosenFrame a b
  obtain ⟨i,_,hi⟩ := exterior (e.symm north) ((e.symm.norm_map north).trans norm_north)
    e (e.apply_symm_apply north) (frame_off a b)
  exact ⟨i,hi⟩

end
end MaxCover.ExteriorSpec
