import Lumii.Reduction.Placement

open scoped InnerProductSpace
open Lumii.SphereChart Lumii.SphereDepth Lumii.CapTransfer Lumii.Reduction

namespace Lumii.Localize.Profile

variable {ι : Type} {a : ι → Space} {b : ι → ℝ} {i j : ι}

private theorem lift_rim_iff
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) (hi : IsRegular a b i)
    (p : Plane) :
    ⟪a i, lift p⟫_ℝ = b i ↔
      ‖p - (capChart a b hoff).center i‖ ^ 2 = (capChart a b hoff).sq i := by
  have hk := hoff i hi
  have hd : 0 < 1 + p 0 ^ 2 + p 1 ^ 2 := by positivity
  simp only [capChart, ite_eq_left hi, regCenter, regRadiusSq]
  calc
    ⟪a i, lift p⟫_ℝ = b i ↔ ⟪a i, lift p⟫_ℝ - b i = 0 := sub_eq_zero.symm
    _ ↔ (⟪a i, lift p⟫_ℝ - b i) * (1 + p 0 ^ 2 + p 1 ^ 2) = 0 :=
      (mul_eq_zero_iff_right (ne_of_gt hd)).symm
    _ ↔ (a i 2 - b i) * (‖p - circleCenter (a i) (b i)‖ ^ 2 - radiusSq (a i) (b i)) = 0 := by
      rw [cap_residual_mul, quadratic_factor (a i) (b i) hk]
    _ ↔ ‖p - circleCenter (a i) (b i)‖ ^ 2 = radiusSq (a i) (b i) :=
      (mul_eq_zero_iff_left (sub_ne_zero.mpr hk)).trans sub_eq_zero

theorem rim_project
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) (hi : IsRegular a b i)
    {x : Space} (hx : ‖x‖ = 1) (he : ⟪a i, x⟫_ℝ = b i) :
    x ≠ north ∧ ‖project x - (capChart a b hoff).center i‖ ^ 2 = (capChart a b hoff).sq i := by
  have hn : x ≠ north := by
    rintro rfl
    exact hoff i hi ((inner_north (a i)).symm.trans he)
  refine ⟨hn, (lift_rim_iff hoff hi (project x)).mp ?_⟩
  rwa [lift_project hx hn]

theorem distinct_keys
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) (hi : IsRegular a b i)
    (hj : IsRegular a b j) {u : Space} (hu : ‖u‖ = 1)
    (hei : ⟪a i, u⟫_ℝ = b i) (hjlt : ⟪a j, u⟫_ℝ < b j) :
    let C := capChart a b hoff
    (C.center i, C.sq i) ≠ (C.center j, C.sq j) := by
  dsimp only
  intro hk
  injection hk with hc hs
  obtain ⟨hn, hr⟩ := rim_project hoff hi hu hei
  have he := (lift_rim_iff hoff hj (project u)).mpr (by rwa [← hc, ← hs])
  rw [lift_project hu hn] at he
  exact (ne_of_lt hjlt) he

end Lumii.Localize.Profile
