import Lumii.StereographicCaps

/-! Explicit planar circle contact candidates, including tangencies. -/

namespace Lumii.PlanarCandidates
open Lumii.SphereChart
noncomputable section

def rightMark (k : Plane × ℝ) : Plane :=
  k.1 + WithLp.toLp 2 ![Real.sqrt k.2, 0]

theorem rightMark_on (k : Plane × ℝ) (hr : 0 < k.2) :
    ‖rightMark k - k.1‖ ^ 2 = k.2 := by
  rw [rightMark, add_sub_cancel_left, norm_sq_plane]
  simp [Real.sq_sqrt (le_of_lt hr)]

def perp (d : Plane) : Plane := WithLp.toLp 2 ![-d 1, d 0]

/-- Intersections of two circle boundaries: `t` locates the chord midpoint and
`D` is the squared perpendicular offset relative to the center difference. -/
def pairPoints (k l : Plane × ℝ) : Finset Plane :=
  if k.1 = l.1 then ∅ else
    let d := l.1 - k.1
    let z := ‖d‖ ^ 2
    let t := (k.2 - l.2 + z) / (2 * z)
    let D := k.2 / z - t ^ 2
    if D < 0 then ∅ else
      let c := k.1 + t • d
      {c + Real.sqrt D • perp d, c - Real.sqrt D • perp d}

theorem card_pairPoints_le (k l : Plane × ℝ) : (pairPoints k l).card ≤ 2 := by
  classical
  unfold pairPoints
  split
  · simp
  · dsimp only
    split
    · simp
    · exact le_trans (Finset.card_insert_le _ _) (by simp)

theorem mem_pairPoints_of_on {k l : Plane × ℝ} (hne : k ≠ l) {u : Plane}
    (hk : ‖u - k.1‖ ^ 2 = k.2) (hl : ‖u - l.1‖ ^ 2 = l.2) : u ∈ pairPoints k l := by
  classical
  have hc : k.1 ≠ l.1 := by
    intro h
    apply hne
    have hr : k.2 = l.2 := by rw [← hk, ← hl, h]
    exact Prod.ext h hr
  let d : Plane := l.1 - k.1
  let w : Plane := u - k.1
  let z : ℝ := ‖d‖ ^ 2
  let t : ℝ := (k.2 - l.2 + z) / (2 * z)
  let q : ℝ := (d 0 * w 1 - d 1 * w 0) / z
  let D : ℝ := k.2 / z - t ^ 2
  have hd : d ≠ 0 := by simp [d, sub_ne_zero, hc.symm]
  have hz : 0 < z := by dsimp [z]; exact sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hz0 : z ≠ 0 := ne_of_gt hz
  have hzcoord : z = d 0 ^ 2 + d 1 ^ 2 := norm_sq_plane d
  have hw : w 0 ^ 2 + w 1 ^ 2 = k.2 := by
    simpa [w, norm_sq_plane] using hk
  have hl' : (w 0 - d 0) ^ 2 + (w 1 - d 1) ^ 2 = l.2 := by
    simpa [w, d, norm_sq_plane, sub_sub_sub_cancel_right] using hl
  have ht : t * z = w 0 * d 0 + w 1 * d 1 := by
    dsimp [t]
    field_simp
    nlinarith [hzcoord, hw, hl']
  have hq : q ^ 2 = D := by
    dsimp [q, D]
    field_simp
    nlinarith [hzcoord, hw, ht, sq_nonneg (w 0 * d 1 - w 1 * d 0),
      sq_nonneg (w 0 * d 0 + w 1 * d 1)]
  have hD : 0 ≤ D := by rw [← hq]; positivity
  have hroot : q = Real.sqrt D ∨ q = -Real.sqrt D := by
    have hs := Real.sq_sqrt hD
    exact (sq_eq_sq_iff_eq_or_eq_neg).mp (hq.trans hs.symm)
  have hdecomp : w = t • d + q • perp d := by
    have h0 := congrArg (fun x : ℝ => x * d 0) ht
    have h1 := congrArg (fun x : ℝ => x * d 1) ht
    have hz0w := congrArg (fun x : ℝ => x * w 0) hzcoord
    have hz1w := congrArg (fun x : ℝ => x * w 1) hzcoord
    ext i
    fin_cases i <;> simp [q, perp] <;> field_simp <;> nlinarith [h0, h1, hz0w, hz1w]
  unfold pairPoints
  rw [ite_eq_right hc]
  dsimp only
  change u ∈ (if D < 0 then (∅ : Finset Plane) else
    {k.1 + t • d + Real.sqrt D • perp d, k.1 + t • d - Real.sqrt D • perp d})
  rw [ite_eq_right (not_lt.mpr hD)]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hroot with h | h
  · left
    rw [← h]
    have := hdecomp
    dsimp [w] at this
    have he := sub_eq_iff_eq_add.mp this
    calc
      u = (t • d + q • perp d) + k.1 := he
      _ = k.1 + t • d + q • perp d := by abel
  · right
    rw [← neg_eq_iff_eq_neg] at h
    rw [← h]
    have := hdecomp
    dsimp [w] at this
    have he := sub_eq_iff_eq_add.mp this
    simp only [neg_smul, sub_neg_eq_add]
    calc
      u = (t • d + q • perp d) + k.1 := he
      _ = k.1 + t • d + q • perp d := by abel

theorem on_of_mem_pairPoints {k l : Plane × ℝ} {u : Plane}
    (hu : u ∈ pairPoints k l) : ‖u - k.1‖ ^ 2 = k.2 ∧ ‖u - l.1‖ ^ 2 = l.2 := by
  classical
  let d : Plane := l.1 - k.1
  let z : ℝ := ‖d‖ ^ 2
  let t : ℝ := (k.2 - l.2 + z) / (2 * z)
  let D : ℝ := k.2 / z - t ^ 2
  by_cases hc : k.1 = l.1
  · simp [pairPoints, hc] at hu
  have hd : d ≠ 0 := by simp [d, sub_ne_zero, Ne.symm hc]
  have hz : z ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hd))
  have hzcoord : z = d 0 ^ 2 + d 1 ^ 2 := norm_sq_plane d
  have hu' : u ∈ (if D < 0 then (∅ : Finset Plane) else
      {k.1 + t • d + Real.sqrt D • perp d,
       k.1 + t • d - Real.sqrt D • perp d}) := by
    simpa only [pairPoints, ite_eq_right hc] using hu
  by_cases hD : D < 0
  · simp [hD] at hu'
  have hs : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt (le_of_not_gt hD)
  have h1 : z * (t ^ 2 + D) = k.2 := by
    dsimp [D]
    field_simp
    ring
  have h2 : z * ((t - 1) ^ 2 + D) = l.2 := by
    dsimp [D, t]
    field_simp
    ring
  have aux (q : ℝ) (hq : q ^ 2 = D) :
      ‖(k.1 + t • d + q • perp d) - k.1‖ ^ 2 = k.2 ∧
      ‖(k.1 + t • d + q • perp d) - l.1‖ ^ 2 = l.2 := by
    constructor <;> rw [norm_sq_plane] <;> simp only [PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, perp,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    · nlinarith [h1, hzcoord, hq]
    · have hd0 : d 0 = l.1 0 - k.1 0 := rfl
      have hd1 : d 1 = l.1 1 - k.1 1 := rfl
      have hl0 : l.1 0 = d 0 + k.1 0 := by linarith
      have hl1 : l.1 1 = d 1 + k.1 1 := by linarith
      rw [hl0, hl1]
      nlinarith [h2, hzcoord, hq]
  rw [ite_eq_right hD] at hu'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
  rcases hu' with h | h
  · subst u
    exact aux (Real.sqrt D) hs
  · subst u
    simpa only [neg_smul, sub_eq_add_neg] using aux (-Real.sqrt D) (by simpa using hs)

theorem mem_pairPoints_iff {k l : Plane × ℝ} (hne : k ≠ l) {u : Plane} :
    u ∈ pairPoints k l ↔ ‖u - k.1‖ ^ 2 = k.2 ∧ ‖u - l.1‖ ^ 2 = l.2 := by
  constructor
  · exact on_of_mem_pairPoints
  · rintro ⟨hk, hl⟩
    exact mem_pairPoints_of_on hne hk hl

end
end Lumii.PlanarCandidates
