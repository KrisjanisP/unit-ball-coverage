import Lumii.Reduction.Frontier

/-!
The six-point refit example: a tetrahedral core admits no common radius
`3/2` fit for any three of its vertices, while the three diagonal points
share a fit.
-/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus.RefitExample

noncomputable section

def radius : ℝ := 3 / 2

def point : ℕ → Space
  | 0 => WithLp.toLp 2 ![1, 1, 1]
  | 1 => WithLp.toLp 2 ![2, 2, 2]
  | 2 => WithLp.toLp 2 ![5 / 2, 5 / 2, 5 / 2]
  | 3 => WithLp.toLp 2 ![1, -1, -1]
  | 4 => WithLp.toLp 2 ![-1, 1, -1]
  | 5 => WithLp.toLp 2 ![-1, -1, 1]
  | _ => 0

def core (i : ℕ) : Prop := i = 0 ∨ 3 ≤ i

def hub : Space := WithLp.toLp 2 ![7 / 4, 7 / 4, 7 / 4]

private theorem dist_sq_coords (x y : Space) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply]

theorem near_iff (i j : ℕ) (hi : i < 6) (hj : j < 6) :
    dist (point i) (point j) ≤ 2 * radius ↔ (core i ∧ core j) ∨ (i < 3 ∧ j < 3) := by
  rw [← sq_le_sq₀ dist_nonneg (by norm_num [radius] : 0 ≤ 2 * radius), dist_sq_coords]
  interval_cases i <;> interval_cases j <;> norm_num [point, core, radius]

theorem hub_hits (i : ℕ) (hi : i < 3) : dist hub (point i) ≤ radius := by
  rw [← sq_le_sq₀ dist_nonneg (by norm_num [radius] : 0 ≤ radius), dist_sq_coords]
  interval_cases i <;> norm_num [point, hub, radius]

private theorem core_dist_sq (i j : ℕ) (hi : i < 6) (hj : j < 6)
    (ci : core i) (cj : core j) (hij : i ≠ j) : dist (point i) (point j) ^ 2 = 8 := by
  rw [dist_sq_coords]
  interval_cases i <;> interval_cases j <;> norm_num [point, core] at *

private theorem pair_dist_sq_le (a b c x : Space) :
    dist a b ^ 2 + dist a c ^ 2 + dist b c ^ 2 ≤
      3 * (dist x a ^ 2 + dist x b ^ 2 + dist x c ^ 2) := by
  have h :
      3 * (dist x a ^ 2 + dist x b ^ 2 + dist x c ^ 2) -
        (dist a b ^ 2 + dist a c ^ 2 + dist b c ^ 2) =
      (3 * x 0 - a 0 - b 0 - c 0) ^ 2 +
        (3 * x 1 - a 1 - b 1 - c 1) ^ 2 + (3 * x 2 - a 2 - b 2 - c 2) ^ 2 := by
    simp only [dist_sq_coords]
    ring
  exact sub_nonneg.mp (by rw [h]; positivity)

theorem no_face (i j k : ℕ) (hi : i < 6) (hj : j < 6) (hk : k < 6)
    (ci : core i) (cj : core j) (ck : core k) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x : Space) (di : dist x (point i) ≤ radius) (dj : dist x (point j) ≤ radius)
    (dk : dist x (point k) ≤ radius) : False := by
  have hr : 0 ≤ radius := by norm_num [radius]
  have sq_le (p : Space) (hp : dist x p ≤ radius) : dist x p ^ 2 ≤ radius ^ 2 :=
    (sq_le_sq₀ dist_nonneg hr).mpr hp
  have h := pair_dist_sq_le (point i) (point j) (point k) x
  rw [core_dist_sq i j hi hj ci cj hij, core_dist_sq i k hi hk ci ck hik,
    core_dist_sq j k hj hk cj ck hjk] at h
  have hsum := add_le_add (add_le_add (sq_le (point i) di) (sq_le (point j) dj))
    (sq_le (point k) dk)
  norm_num [radius] at hsum
  linarith only [h, hsum]

end
end Lumii.Driver.Consensus.RefitExample
