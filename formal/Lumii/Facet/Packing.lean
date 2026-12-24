import Lumii.StereographicCaps

/-! Local planar packing bound for the correction to Chazelle-Lee, Lemma 9. -/

namespace Lumii.Facet

open Lumii.SphereChart NormedSpace
open scoped InnerProductSpace

private lemma separated_directions {p q : Plane} (hp : ‖p‖ ≤ 2) (hq : ‖q‖ ≤ 2)
    (hd : 2 < dist p q) : ⟪normalize p, normalize q⟫_ℝ < 1 / 2 := by
  have hs : 4 < ‖p - q‖ ^ 2 := by
    rw [dist_eq_norm] at hd
    nlinarith
  rw [norm_sub_sq_real] at hs
  have hi : ⟪p, q⟫_ℝ = ‖p‖ * (‖q‖ * ⟪normalize p, normalize q⟫_ℝ) := by
    rw [← real_inner_smul_right, ← real_inner_smul_left, norm_smul_normalize,
      norm_smul_normalize]
  rw [hi] at hs
  by_contra! h
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (norm_nonneg q)) (norm_nonneg p)
  rcases le_total ‖p‖ ‖q‖ with hle | hle
  · nlinarith [mul_le_mul_of_nonneg_left hle (norm_nonneg p), norm_nonneg q]
  · nlinarith [mul_le_mul_of_nonneg_left hle (norm_nonneg q), norm_nonneg p]

private noncomputable def det (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma inner_coords (u v : Plane) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, RCLike.inner_apply, mul_comm]

/-- In the frame with horizontal axis `u`, the coordinates are dot and determinant. -/
private lemma frame_inner {u : Plane} (hu : ‖u‖ = 1) (v w : Plane) :
    ⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ + det u v * det u w = ⟪v, w⟫_ℝ := by
  calc
    _ = ‖u‖ ^ 2 * ⟪v, w⟫_ℝ := by
      simp only [inner_coords, det, norm_sq_plane]
      ring
    _ = _ := by rw [hu, one_pow, one_mul]

private noncomputable def sector (x y : ℝ) : Bool × Bool :=
  (decide (0 ≤ y), decide (x < -(1 / 2)))

/-- Order the horizontal squares so the smaller vertical square is `y²`. -/
private lemma sector_bound {x y z w : ℝ} (hv : x ^ 2 + y ^ 2 = 1)
    (hw : z ^ 2 + w ^ 2 = 1) (hx : x < 1 / 2)
    (hc : sector x y = sector z w) (ho : z ^ 2 ≤ x ^ 2) :
    1 / 2 ≤ x * z + y * w := by
  simp only [sector, Prod.mk.injEq, decide_eq_decide] at hc
  have hyw : 0 ≤ y * w := by
    by_cases hy : 0 ≤ y
    · exact mul_nonneg hy (hc.1.mp hy)
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hy)
        (le_of_not_ge (mt hc.1.mpr hy))
  have hy : y ^ 2 ≤ y * w := by
    apply (sq_le_sq₀ (sq_nonneg y) hyw).mp
    rw [mul_pow]
    have h : y ^ 2 ≤ w ^ 2 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg y)]
  by_cases h : x < -(1 / 2)
  · have hleft := hc.2.mp h
    have hxz : x ≤ z := by nlinarith
    have hmin : -1 ≤ x := by nlinarith [sq_nonneg y]
    nlinarith [mul_nonneg (show 0 ≤ 1 + x by linarith) (sub_nonneg.mpr hxz)]
  · have hmid : x ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [sq_nonneg (x + z)]

/-- A closed disk of radius two contains at most five points at pairwise
distances strictly greater than two. -/
theorem at_most_five {ι : Type} [Fintype ι] (p : ι → Plane) (h : ∀ i, ‖p i‖ ≤ 2)
    (hd : ∀ i j, i ≠ j → 2 < dist (p i) (p j)) : Fintype.card ι ≤ 5 := by
  classical
  by_cases hc : Fintype.card ι ≤ 1
  · omega
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_not_ge hc)
  let v (i : ι) := normalize (p i)
  have hv (i : ι) : ‖v i‖ = 1 := by
    apply norm_normalize
    obtain ⟨j, hji⟩ := exists_ne i
    intro hi
    have hij := hd i j hji.symm
    rw [hi, dist_zero_left] at hij
    exact (h j).not_gt hij
  have sep (i j : ι) (hne : i ≠ j) : ⟪v i, v j⟫_ℝ < 1 / 2 :=
    separated_directions (h i) (h j) (hd i j hne)
  obtain ⟨a⟩ := (inferInstance : Nonempty ι)
  let x (i : ι) := ⟪v a, v i⟫_ℝ
  let y (i : ι) := det (v a) (v i)
  have unit (i : ι) : x i ^ 2 + y i ^ 2 = 1 := by
    rw [sq, sq, frame_inner (hv a), real_inner_self_eq_norm_sq, hv, one_pow]
  have bound : (Finset.univ.erase a).card ≤ (Finset.univ : Finset (Bool × Bool)).card := by
    refine Finset.card_le_card_of_injOn (fun i => sector (x i) (y i))
      (fun _ _ => Finset.mem_univ _) ?_
    intro i hi j hj he
    have hi' : x i < 1 / 2 := sep a i (Finset.mem_erase.mp hi).1.symm
    have hj' : x j < 1 / 2 := sep a j (Finset.mem_erase.mp hj).1.symm
    by_contra hne
    apply (sep i j hne).not_ge
    rw [← frame_inner (hv a)]
    rcases le_total (x j ^ 2) (x i ^ 2) with ho | ho
    · exact sector_bound (unit i) (unit j) hi' he ho
    · rw [mul_comm _ ⟪v a, v j⟫_ℝ, mul_comm _ (det (v a) (v j))]
      exact sector_bound (unit j) (unit i) hj' he.symm ho
  rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at bound
  omega

end Lumii.Facet
