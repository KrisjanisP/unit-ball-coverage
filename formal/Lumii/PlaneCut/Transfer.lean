import Lumii.PlaneCut.Pairs

/-! From one-rim approximation to a bound on the pair rate, and from
the absence of sampled conflicts to a short child list. -/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut
noncomputable section
open scoped BigOperators

def meet (T : Set Plane) (u v : Plane × ℝ) : Prop :=
  u ≠ v ∧ ∃ x ∈ T, ‖x - u.1‖^2 = u.2 ∧ ‖x - v.1‖^2 = v.2

def row (F : Finset (Plane × ℝ)) (T : Set Plane) (ν : Plane × ℝ → ℝ)
    (u : Plane × ℝ) : ℝ := by
  classical
  exact ∑ v ∈ F.filter (meet T u), ν v

def delta (F : Finset (Plane × ℝ)) (T : Set Plane) (ν : Plane × ℝ → ℝ) : ℝ :=
  (∑ u ∈ F, ν u * row F T ν u) / 2

theorem meet_swap (T : Set Plane) (u v : Plane × ℝ) :
    meet T u v ↔ meet T v u := by
  constructor <;> rintro ⟨hne, x, hx, hu, hv⟩
  · exact ⟨Ne.symm hne, x, hx, hv, hu⟩
  · exact ⟨Ne.symm hne, x, hx, hv, hu⟩

private theorem mixed_swap (F : Finset (Plane × ℝ)) (T : Set Plane)
    (μ ν : Plane × ℝ → ℝ) :
    (∑ u ∈ F, μ u * row F T ν u) = ∑ u ∈ F, ν u * row F T μ u := by
  classical
  simp only [row, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  rw [meet_swap T v u]
  split <;> simp [mul_comm]

private theorem mixed_close (F : Finset (Plane × ℝ)) (T : Set Plane)
    (μ ν w : Plane × ℝ → ℝ) (η : ℝ)
    (hw : ∀ u ∈ F, 0 ≤ w u) (hs : (∑ u ∈ F, w u) = 1)
    (ha : ∀ u ∈ F, |row F T μ u - row F T ν u| ≤ η) :
    (∑ u ∈ F, w u * row F T ν u) ≤
      (∑ u ∈ F, w u * row F T μ u) + η := by
  have h : (∑ u ∈ F, w u * (row F T ν u - row F T μ u)) ≤
      ∑ u ∈ F, w u * η := by
    apply Finset.sum_le_sum
    intro u hu
    exact mul_le_mul_of_nonneg_left (by have := (abs_le.mp (ha u hu)).1; linarith) (hw u hu)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul] at h
  linarith

theorem delta_bound (F : Finset (Plane × ℝ)) (T : Set Plane)
    (μ ν : Plane × ℝ → ℝ) (η : ℝ)
    (hk : 0 < (F.card : ℝ))
    (hμ : ∀ u ∈ F, 0 ≤ μ u) (hν : ∀ u ∈ F, 0 ≤ ν u)
    (hsμ : (∑ u ∈ F, μ u) = 1) (hsν : (∑ u ∈ F, ν u) = 1)
    (hupper : ∀ u ∈ F, μ u ≤ 2 / (F.card : ℝ))
    (happrox : ∀ u ∈ F, |row F T μ u - row F T ν u| ≤ η) :
    delta F T ν ≤ 4 * unorderedPairCount F T / (F.card : ℝ)^2 + η := by
  classical
  have h1 := mixed_close F T μ ν μ η hμ hsμ happrox
  have h2 := mixed_close F T μ ν ν η hν hsν happrox
  rw [← mixed_swap F T μ ν] at h2
  have hpair : (∑ u ∈ F, μ u * row F T μ u) ≤
      ((pairs F T).card : ℝ) * (4 / (F.card : ℝ)^2) := by
    have heq : (∑ u ∈ F, μ u * row F T μ u) =
        ∑ p ∈ pairs F T, μ p.1 * μ p.2 := by
      simp only [row, pairs, meet, Finset.sum_filter, Finset.sum_product,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro v hv
      by_cases h : u ≠ v ∧ ∃ x ∈ T, ‖x - u.1‖^2 = u.2 ∧ ‖x - v.1‖^2 = v.2
      · simp [h]
      · simp [h]
    rw [heq]
    calc
      _ ≤ ∑ _p ∈ pairs F T, 4 / (F.card : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1)
        have hm := mul_le_mul (hupper p.1 hp'.1) (hupper p.2 hp'.2)
          (hμ p.2 hp'.2) (by positivity : 0 ≤ 2 / (F.card : ℝ))
        have he : (2 / (F.card : ℝ)) * (2 / (F.card : ℝ)) =
            4 / (F.card : ℝ)^2 := by ring
        linarith
      _ = _ := by simp
  unfold delta unorderedPairCount
  have he : 4 * (((pairs F T).card : ℝ) / 2) / (F.card : ℝ)^2 =
      ((pairs F T).card : ℝ) * (4 / (F.card : ℝ)^2) / 2 := by ring
  rw [he]
  linarith

theorem child_bound (F H U : Finset (Plane × ℝ)) (μ ν : Plane × ℝ → ℝ)
    (ρ : ℝ) (hUF : U ⊆ F) (_hHF : H ⊆ F) (hdisj : Disjoint U H)
    (hheavy : (∑ u ∈ U, ν u) > 1 / (4 * ρ) → ¬ Disjoint U H)
    (happrox : |(∑ u ∈ U, μ u) - (∑ u ∈ U, ν u)| ≤ 1 / (16 * ρ))
    (hlower : ∀ u ∈ F, 1 / (2 * (F.card : ℝ)) ≤ μ u)
    (hk : 0 < (F.card : ℝ)) (hρ : 2 ≤ ρ) :
    (U.card : ℝ) ≤ 5 * (F.card : ℝ) / (8 * ρ) ∧
      (U.card : ℝ) < (F.card : ℝ) / ρ := by
  have hr : 0 < ρ := by linarith
  have hn : (∑ u ∈ U, ν u) ≤ 1 / (4 * ρ) := by
    by_contra h
    exact hheavy (by linarith) hdisj
  have ha := (abs_le.mp happrox).2
  have hs : (U.card : ℝ) * (1 / (2 * (F.card : ℝ))) ≤ ∑ u ∈ U, μ u := by
    simpa using (Finset.sum_le_sum (s := U) (fun u hu => hlower u (hUF hu)))
  have hb : (U.card : ℝ) ≤ 5 * (F.card : ℝ) / (8 * ρ) := by
    have h := hs.trans (show (∑ u ∈ U, μ u) ≤ 1 / (4 * ρ) + 1 / (16 * ρ) by linarith)
    field_simp at h ⊢
    nlinarith
  constructor
  · exact hb
  · have hp : 0 < (F.card : ℝ) / ρ := div_pos hk hr
    have he : 5 * (F.card : ℝ) / (8 * ρ) = (5 / 8 : ℝ) * ((F.card : ℝ) / ρ) := by ring
    rw [he] at hb
    linarith

end
end Lumii.PlaneCut
