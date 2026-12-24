import Lumii.StereographicCaps

/-! Exact disk coordinates and inequalities for the five-component example. -/

namespace Lumii.Facet

open Lumii.SphereChart

noncomputable section

def pt (a b : ℝ) : Plane := WithLp.toLp 2 ![a,b]

def peripheral : Fin 5 → Plane :=
  ![pt (49/25) 0, pt (3/5) (37/20), pt (-8/5) (23/20),
    pt (-8/5) (-23/20), pt (3/5) (-37/20)]

def added : Plane := pt (-399/200) 0

def off : Option (Fin 5) → Plane
  | none => added
  | some i => peripheral i

@[simp] theorem pt_zero (a b : ℝ) : pt a b 0 = a := rfl

@[simp] theorem pt_one (a b : ℝ) : pt a b 1 = b := rfl

private theorem dist_sq_plane (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane]
  simp only [PiLp.sub_apply]

theorem off_norm_sq_gt_two (i : Option (Fin 5)) : 2 < ‖off i‖ ^ 2 := by
  cases i with
  | none => norm_num [off, added, norm_sq_plane]
  | some i => fin_cases i <;> norm_num [off, peripheral, norm_sq_plane]

theorem off_norm_lt_two (i : Option (Fin 5)) : ‖off i‖ < 2 := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
  cases i with
  | none => norm_num [off, added, norm_sq_plane]
  | some i => fin_cases i <;> norm_num [off, peripheral, norm_sq_plane]

/-- Every pair of peripheral closed unit disks is disjoint. -/
theorem peripheral_dist_gt_two {i j : Fin 5} (h : i ≠ j) :
    2 < dist (peripheral i) (peripheral j) := by
  rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 2) dist_nonneg, dist_sq_plane]
  fin_cases i <;> fin_cases j <;> norm_num [peripheral] at *

/-- The cap of the added disk inside the central disk lies in a narrow strip. -/
theorem added_cap_coord_bounds {x : Plane} (hx : ‖x‖ ≤ 1) (ha : dist x added ≤ 1) :
    x 0 ≤ -199/200 ∧ |x 1| < 1/10 := by
  have ha' := (sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2 ha
  simp only [dist_sq_plane, added, pt_zero, pt_one, sub_zero, one_pow] at ha'
  have hleft : x 0 ≤ -199/200 := by
    have hs : (x 0 - (-399/200)) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      nlinarith only [ha', sq_nonneg (x 1)]
    have hab := sq_le_sq.mp hs
    rw [abs_one] at hab
    linarith only [hab, le_abs_self (x 0 - (-399/200))]
  refine ⟨hleft, ?_⟩
  have hx' := (sq_le_sq₀ (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ 1)).2 hx
  rw [norm_sq_plane] at hx'
  have hs : ((199 : ℝ)/200) ^ 2 ≤ (-x 0) ^ 2 :=
    (sq_le_sq₀ (by norm_num) (by linarith only [hleft])).2 (by linarith only [hleft])
  have hy : x 1 ^ 2 < ((1 : ℝ)/10) ^ 2 := by nlinarith only [hs, hx']
  simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 1/10)] using sq_lt_sq.mp hy

private theorem one_lt_dist_pt_of_horizontal {x : Plane} {a b : ℝ}
    (h : 1 < |x 0 - a|) : 1 < dist x (pt a b) := by
  have hs : (1 : ℝ) ^ 2 < (x 0 - a) ^ 2 := sq_lt_sq.mpr (by simpa only [abs_one] using h)
  rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) dist_nonneg, dist_sq_plane, pt_zero, pt_one]
  linarith only [hs, sq_nonneg (x 1 - b)]

private theorem one_lt_dist_pt_of_vertical {x : Plane} {a b : ℝ}
    (h : 1 < |x 1 - b|) : 1 < dist x (pt a b) := by
  have hs : (1 : ℝ) ^ 2 < (x 1 - b) ^ 2 := sq_lt_sq.mpr (by simpa only [abs_one] using h)
  rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) dist_nonneg, dist_sq_plane, pt_zero, pt_one]
  linarith only [hs, sq_nonneg (x 0 - a)]

/-- The added cap does not touch any of the five peripheral caps. -/
theorem added_cap_separation (x : Plane) (hx : ‖x‖ ≤ 1) (ha : dist x added ≤ 1)
    (i : Fin 5) : 1 < dist x (peripheral i) := by
  obtain ⟨hleft, hy⟩ := added_cap_coord_bounds hx ha
  obtain ⟨hbelow, habove⟩ := abs_lt.mp hy
  fin_cases i <;> simp [peripheral]
  · apply one_lt_dist_pt_of_horizontal
    linarith only [hleft, neg_le_abs (x 0 - 49/25)]
  · apply one_lt_dist_pt_of_horizontal
    linarith only [hleft, neg_le_abs (x 0 - 3/5)]
  · apply one_lt_dist_pt_of_vertical
    linarith only [habove, neg_le_abs (x 1 - 23/20)]
  · apply one_lt_dist_pt_of_vertical
    linarith only [hbelow, le_abs_self (x 1 - (-23/20))]
  · apply one_lt_dist_pt_of_horizontal
    linarith only [hleft, neg_le_abs (x 0 - 3/5)]

/-- The top and bottom points of every noncentral disk lie strictly outside the
central disk. -/
theorem off_poles_outside (i : Option (Fin 5)) :
    1 < ‖off i + pt 0 1‖ ∧ 1 < ‖off i + pt 0 (-1)‖ := by
  constructor <;> rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg _), norm_sq_plane]
  all_goals
    cases i with
    | none => norm_num [off, added, PiLp.add_apply]
    | some i => fin_cases i <;> norm_num [off, peripheral, PiLp.add_apply]

/-- A nonpolar rim point of the central disk that is in none of the other disks. -/
theorem exposed_rim_point :
    ‖pt (4/5) (3/5)‖ = 1 ∧
      (∀ i, 1 < dist (pt (4/5) (3/5)) (off i)) ∧
      pt (4/5) (3/5) ≠ pt 0 1 ∧ pt (4/5) (3/5) ≠ pt 0 (-1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs : ‖pt (4/5) (3/5)‖ ^ 2 = 1 := by norm_num [norm_sq_plane]
    nlinarith only [hs, norm_nonneg (pt (4/5) (3/5))]
  · intro i
    rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) dist_nonneg, dist_sq_plane]
    cases i with
    | none => norm_num [off, added]
    | some i => fin_cases i <;> norm_num [off, peripheral]
  · intro h
    have hc := congrArg (fun x : Plane => x 0) h
    norm_num at hc
  · intro h
    have hc := congrArg (fun x : Plane => x 0) h
    norm_num at hc

/-- The common points of the central and added circles have this first coordinate. -/
theorem anchor_coord_zero {x : Plane} (hx : ‖x‖ = 1) (ha : dist x added = 1) :
    x 0 = -399/400 := by
  have hx' := norm_sq_plane x
  have ha' := dist_sq_plane x added
  rw [hx] at hx'
  rw [ha] at ha'
  simp only [added, pt_zero, pt_one, sub_zero] at ha'
  nlinarith only [hx', ha']

/-- The antipode of either anchor is strictly inside the rightmost peripheral disk. -/
theorem antipode_inside_peripheral_zero {x : Plane} (hx : ‖x‖ = 1) (ha : dist x added = 1) :
    dist (-x) (peripheral 0) < 1 := by
  have hleft := anchor_coord_zero hx ha
  have hx' := norm_sq_plane x
  rw [hx, hleft] at hx'
  rw [← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1), dist_sq_plane]
  simp only [peripheral, Matrix.cons_val_zero, PiLp.neg_apply, pt_zero, pt_one, sub_zero, hleft]
  nlinarith only [hx']

/-- The two anchors are exactly the intersections of the central and added circles. -/
theorem anchors_iff (x : Plane) :
    ‖x‖ = 1 ∧ dist x added = 1 ↔
      x = pt (-399/400) (Real.sqrt 799 / 400) ∨
      x = pt (-399/400) (-(Real.sqrt 799 / 400)) := by
  have hsqrt : (Real.sqrt 799 / 400) ^ 2 = 799 / 160000 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · rintro ⟨hx, ha⟩
    have hleft := anchor_coord_zero hx ha
    have hx' := norm_sq_plane x
    rw [hx, hleft] at hx'
    have hy : x 1 ^ 2 = (Real.sqrt 799 / 400) ^ 2 := by
      rw [hsqrt]
      linarith only [hx']
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with hy | hy
    · left
      apply PiLp.ext
      intro j
      fin_cases j
      · exact hleft
      · exact hy
    · right
      apply PiLp.ext
      intro j
      fin_cases j
      · exact hleft
      · exact hy
  · have hmem (y : ℝ) (hy : y ^ 2 = 799 / 160000) :
        ‖pt (-399/400) y‖ = 1 ∧ dist (pt (-399/400) y) added = 1 := by
      have hn : ‖pt (-399/400) y‖ ^ 2 = 1 := by norm_num [norm_sq_plane, hy]
      have hd : dist (pt (-399/400) y) added ^ 2 = 1 := by norm_num [dist_sq_plane, added, hy]
      constructor
      · nlinarith only [hn, norm_nonneg (pt (-399/400) y)]
      · nlinarith only [hd, dist_nonneg (x := pt (-399/400) y) (y := added)]
    rintro (rfl | rfl)
    · exact hmem _ hsqrt
    · exact hmem _ (by rw [neg_sq, hsqrt])

end
end Lumii.Facet
