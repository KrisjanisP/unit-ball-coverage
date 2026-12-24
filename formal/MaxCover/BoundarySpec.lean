import Lumii.Driver.Unit

/-!
Boundary regression checks: unique origin optimum with a zero-weight duplicate
row, uniform weighted machine behavior on nonempty and empty inputs, and the
unit-circle optimum of opposite signed balls.
-/

open Lumii.Driver Lumii.PlaneCut.Ram.Scan Lumii.Reduction
open scoped Classical

namespace MaxCover.BoundarySpec
noncomputable section

def points : Fin 3 → Vec 2 :=
  ![WithLp.toLp 2 ![-1,0], WithLp.toLp 2 ![1,0], WithLp.toLp 2 ![1,0]]

def w : Fin 3 → ℝ := ![1,1,0]

private lemma points_zero : points 0 = -points 1 := by
  ext i
  fin_cases i <;> simp [points]

private lemma norm_point_one : ‖points 1‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [points]

private lemma dist_zero_points (i : Fin 3) : dist (0 : Vec 2) (points i) = 1 := by
  fin_cases i
  · change dist (0 : Vec 2) (points 0) = 1
    rw [points_zero, dist_eq_norm, zero_sub, neg_neg, norm_point_one]
  · change dist (0 : Vec 2) (points 1) = 1
    rw [dist_eq_norm, zero_sub, norm_neg, norm_point_one]
  · change dist (0 : Vec 2) (points 1) = 1
    rw [dist_eq_norm, zero_sub, norm_neg, norm_point_one]

theorem weight_origin : weight points w 0 = 2 := by
  rw [weight, Fin.sum_univ_three]
  simp_rw [dist_zero_points, ite_eq_left le_rfl]
  norm_num [w]

theorem covered_origin : covered points 0 = [0, 1, 2] := by
  have hr : List.finRange 3 = [0, 1, 2] := by decide
  rw [covered, hr]
  simp [dist_zero_points]

theorem eq_zero_of_optimal {x : Vec 2} (hx : ∀ y, weight points w y ≤ weight points w x) :
    x = 0 := by
  have hge : 2 ≤ weight points w x := weight_origin.ge.trans (hx 0)
  have hw : weight points w x =
      (if dist x (points 0) ≤ 1 then (1 : ℝ) else 0) +
      (if dist x (points 1) ≤ 1 then 1 else 0) := by
    rw [weight, Fin.sum_univ_three]
    simp [w]
  have h0 : dist x (points 0) ≤ 1 := by
    by_contra hc
    rw [hw, ite_eq_right hc] at hge
    split_ifs at hge <;> norm_num at hge
  have h1 : dist x (points 1) ≤ 1 := by
    by_contra hc
    rw [hw, ite_eq_left h0, ite_eq_right hc] at hge
    norm_num at hge
  rw [points_zero, dist_eq_norm, sub_neg_eq_add] at h0
  rw [dist_eq_norm] at h1
  have hpar := parallelogram_law_with_norm ℝ x (points 1)
  rw [norm_point_one, one_pow] at hpar
  have h0' : ‖x + points 1‖ ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h0
  have h1' : ‖x - points 1‖ ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h1
  have hsq : ‖x‖ ^ 2 ≤ 0 := by linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

theorem optimal_origin {x : Vec 2} (hx : ∀ y, weight points w y ≤ weight points w x) :
    x = 0 ∧ weight points w x = 2 ∧ covered points x = [0, 1, 2] := by
  have hx0 : x = 0 := eq_zero_of_optimal hx
  subst hx0
  exact ⟨rfl, weight_origin, covered_origin⟩

theorem weighted_machine_boundary :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      RunsOn M (start () (fun i => (points i, w i)))
        (finish (0 : Vec 2) 2 ([0, 1, 2] : List (Fin 3)))
        (C * (3 + 1) ^ 2) (C * (3 + 1)) ∧
      ∀ (p₀ : Fin 0 → Vec 2) (w₀ : Fin 0 → ℝ),
        ∃ x₀ : Vec 2,
          RunsOn M (start () (fun i => (p₀ i, w₀ i)))
            (finish x₀ 0 ([] : List (Fin 0))) C C := by
  obtain ⟨M, C, hC, hM⟩ := weighted_unit_ball_machine 2 le_rfl
  have hw : ∀ i : Fin 3, 0 ≤ w i := by
    intro i
    fin_cases i <;> norm_num [w]
  obtain ⟨x, hx, hrun⟩ := hM 3 points w hw
  rw [eq_zero_of_optimal hx, weight_origin, covered_origin] at hrun
  refine ⟨M, C, hC, hrun, fun p₀ w₀ => ?_⟩
  obtain ⟨x₀, _, hrun₀⟩ := hM 0 p₀ w₀ (fun i => Fin.elim0 i)
  have hw0 : weight p₀ w₀ x₀ = 0 := by
    rw [weight]
    exact Fin.sum_univ_zero _
  have hc0 : covered p₀ x₀ = [] := by simp [covered]
  rw [hw0, hc0, Nat.zero_add, one_pow, Nat.mul_one] at hrun₀
  exact ⟨x₀, hrun₀⟩

def signedSides : Fin 2 → Bool := ![true, false]

def signedScore (x : Vec 2) : ℝ :=
  balls (fun _ : Fin 2 => (0 : Vec 2)) (fun _ => 1) signedSides (fun _ => 1) x

private lemma signedScore_eq (x : Vec 2) :
    signedScore x = (if ‖x‖ ≤ 1 then (1 : ℝ) else 0) + (if 1 ≤ ‖x‖ then 1 else 0) := by
  rw [signedScore, balls, Fin.sum_univ_two]
  simp [ballHit, signedSides]

theorem signedScore_le_two (x : Vec 2) : signedScore x ≤ 2 := by
  rw [signedScore_eq]
  split_ifs <;> norm_num

theorem signedScore_eq_two_iff (x : Vec 2) : signedScore x = 2 ↔ ‖x‖ = 1 := by
  rw [signedScore_eq]
  constructor
  · intro h
    have h1 : ‖x‖ ≤ 1 := by
      by_contra hc
      rw [ite_eq_right hc] at h
      split_ifs at h <;> norm_num at h
    have h2 : 1 ≤ ‖x‖ := by
      by_contra hc
      rw [ite_eq_left h1, ite_eq_right hc] at h
      norm_num at h
    exact le_antisymm h1 h2
  · intro hx
    rw [hx, ite_eq_left le_rfl]
    norm_num

theorem signed_optimal_iff (x : Vec 2) :
    (∀ y : Vec 2, signedScore y ≤ signedScore x) ↔ ‖x‖ = 1 := by
  constructor
  · intro hx
    have h1 : signedScore (points 1) = 2 :=
      (signedScore_eq_two_iff (points 1)).mpr norm_point_one
    have hge : 2 ≤ signedScore x := h1.ge.trans (hx (points 1))
    exact (signedScore_eq_two_iff x).mp (le_antisymm (signedScore_le_two x) hge)
  · intro hx y
    rw [(signedScore_eq_two_iff x).mpr hx]
    exact signedScore_le_two y

end
end MaxCover.BoundarySpec
