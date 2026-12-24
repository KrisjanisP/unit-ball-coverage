import Lumii.Localize.NearSupport

namespace Lumii.Localize.Nearest

open scoped BigOperators InnerProductSpace

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nonnegative weights on tight balls certify a quadratic distance gap. -/
theorem normal_gap (p : ι → E) (r : ι → ℝ) (s x : E) (J : Finset ι) (w : ι → ℝ)
    (ht : ∀ i ∈ J, dist x (p i) = r i) (hw : ∀ i ∈ J, 0 ≤ w i)
    (h : s - x = ∑ i ∈ J, (w i) • (x - p i)) {y : E} (hy : y ∈ lens p r J) :
    dist s x ^ 2 + (1 + ∑ i ∈ J, w i) * dist x y ^ 2 ≤ dist s y ^ 2 := by
  have hball : ∀ i ∈ J, 2 * ⟪x - p i, y - x⟫_ℝ ≤ -(‖y - x‖ ^ 2) := by
    intro i hi
    have hle : dist y (p i) ≤ dist x (p i) := (hy i hi).trans_eq (ht i hi).symm
    have hsquare := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hle
    simp only [dist_eq_norm] at hsquare
    rw [show y - p i = (x - p i) + (y - x) by abel, norm_add_sq_real] at hsquare
    linarith only [hsquare]
  have hcross : 2 * ⟪s - x, y - x⟫_ℝ ≤ -((∑ i ∈ J, w i) * ‖y - x‖ ^ 2) := by
    calc
      2 * ⟪s - x, y - x⟫_ℝ = ∑ i ∈ J, 2 * (w i * ⟪x - p i, y - x⟫_ℝ) := by
        rw [h, sum_inner]
        simp only [real_inner_smul_left, Finset.mul_sum]
      _ ≤ ∑ i ∈ J, w i * (-(‖y - x‖ ^ 2)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [← mul_assoc, mul_comm 2 (w i), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hball i hi) (hw i hi)
      _ = -((∑ i ∈ J, w i) * ‖y - x‖ ^ 2) := by
        rw [← Finset.sum_mul, mul_neg]
  rw [dist_comm x y]
  simp only [dist_eq_norm]
  rw [show s - y = (s - x) - (y - x) by abel, norm_sub_sq_real (s - x) (y - x),
    add_mul, one_mul]
  linarith only [hcross]

/-- A nonnegative weighted sum of tight normals certifies the unique nearest point. -/
theorem normal_certificate (p : ι → E) (r : ι → ℝ) (s x : E) (J : Finset ι) (w : ι → ℝ)
    (ht : ∀ i ∈ J, dist x (p i) = r i) (hw : ∀ i ∈ J, 0 ≤ w i)
    (h : s - x = ∑ i ∈ J, (w i) • (x - p i)) :
    Closest s x (lens p r J) := by
  refine ⟨fun i hi => (ht i hi).le, ?_⟩
  intro y hy hle
  by_contra hne
  have hcoef : 0 < 1 + ∑ i ∈ J, w i :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hw)
  have hpos := mul_pos hcoef (pow_pos (dist_pos.mpr (Ne.symm hne)) 2)
  have hsquare := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hle
  have hgap := normal_gap p r s x J w ht hw h hy
  linarith only [hpos, hsquare, hgap]

omit [InnerProductSpace ℝ E] in
/-- A ball containing `s` cannot contain a point more than its diameter from `s`. -/
theorem distant_disjoint (p : ι → E) (r : ℝ) (s x : E) (hd : 2 * r < dist s x)
    (i : ι) (hs : dist s (p i) ≤ r) : r < dist x (p i) := by
  have htri := dist_triangle s (p i) x
  rw [dist_comm (p i) x] at htri
  linarith only [hd, hs, htri]

end Lumii.Localize.Nearest
