import Lumii.PlaneCut.Edges

/-! Interior stationary points on a circular side lie on the centre line. -/

open Set Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut
noncomputable section

def radial (s : Plane × ℝ) (z : Plane) : Finset Plane := by
  classical
  exact {s.1 + (Real.sqrt (s.2 / ‖z - s.1‖^2)) • (z - s.1),
    s.1 - (Real.sqrt (s.2 / ‖z - s.1‖^2)) • (z - s.1)}

theorem card_radial_le (s : Plane × ℝ) (z : Plane) :
    (radial s z).card ≤ 2 := by
  classical
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem radial_stationary {s : Plane × ℝ} {z : Plane} {upper : Bool} {t : ℝ}
    (hne : z ≠ s.1) (hp : 0 < s.2 - (t - s.1 0)^2)
    (he : IsLocalExtr (fun x => ‖arcPath s upper x - z‖ ^ 2) t) :
    arcPath s upper t ∈ radial s z := by
  classical
  let r := Real.sqrt (s.2 - (t - s.1 0)^2)
  let b : ℝ := if upper then 1 else -1
  have hr : 0 < r := Real.sqrt_pos.2 hp
  have hd0 : HasDerivAt (fun x : ℝ => s.2 - (x - s.1 0)^2)
      (-(2 * (t - s.1 0))) t := by
    convert (hasDerivAt_const t s.2).sub (((hasDerivAt_id t).sub_const (s.1 0)).pow 2) using 1
    · ext x; simp
    · simp
  have hd1 : HasDerivAt (fun x : ℝ => Real.sqrt (s.2 - (x - s.1 0)^2))
      (-(2 * (t - s.1 0)) / (2 * r)) t := by
    convert hd0.sqrt (ne_of_gt hp) using 1
  have hd2 : HasDerivAt
      (fun x : ℝ => (x - z 0)^2 +
        (s.1 1 + b * Real.sqrt (s.2 - (x - s.1 0)^2) - z 1)^2)
      (2 * (t - z 0) + 2 * (s.1 1 + b * r - z 1) *
        (b * (-(2 * (t - s.1 0)) / (2 * r)))) t := by
    convert (((hasDerivAt_id t).sub_const (z 0)).pow 2).add
      (((hd1.const_mul b).const_add (s.1 1) |>.sub_const (z 1)).pow 2) using 1 <;>
      simp [r]
    · ext x; simp
  have he' : IsLocalExtr
      (fun x : ℝ => (x - z 0)^2 +
        (s.1 1 + b * Real.sqrt (s.2 - (x - s.1 0)^2) - z 1)^2) t := by
    convert he using 1
    funext x
    simp [norm_sq_plane, arcPath, point, b]
  have hz := he'.hasDerivAt_eq_zero hd2
  have hc : (t - s.1 0) * (z 1 - s.1 1) =
      (b * r) * (z 0 - s.1 0) := by
    have hrne : r ≠ 0 := ne_of_gt hr
    field_simp at hz
    cases upper <;> simp [b] at hz ⊢ <;> nlinarith
  have hby : b * r ≠ 0 := by
    cases upper <;> simp [b, ne_of_gt hr]
  have hy : z 1 - s.1 1 ≠ 0 := by
    intro hy
    have hx : z 0 - s.1 0 = 0 := by
      have := hc
      rw [hy, mul_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hby
    apply hne
    ext i
    fin_cases i
    · change z 0 = s.1 0
      linarith
    · change z 1 = s.1 1
      linarith
  let l := (b * r) / (z 1 - s.1 1)
  have hv : arcPath s upper t - s.1 = l • (z - s.1) := by
    ext i
    fin_cases i
    · change t - s.1 0 = l * (z 0 - s.1 0)
      dsimp [l]
      field_simp
      nlinarith [hc]
    · change s.1 1 + b * r - s.1 1 = l * (z 1 - s.1 1)
      dsimp [l]
      field_simp
      ring
  have hn : ‖z - s.1‖ ≠ 0 := by
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hn2 : ‖z - s.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn
  have hon := arcPath_on s upper t hp.le
  rw [hv, norm_smul] at hon
  have hl : l^2 = s.2 / ‖z - s.1‖^2 := by
    apply (eq_div_iff hn2).2
    simpa [Real.norm_eq_abs, mul_pow, sq_abs] using hon
  have hs : (Real.sqrt (s.2 / ‖z - s.1‖^2))^2 = s.2 / ‖z - s.1‖^2 :=
    Real.sq_sqrt (by rw [← hl]; exact sq_nonneg l)
  have hsign : l = Real.sqrt (s.2 / ‖z - s.1‖^2) ∨
      l = -Real.sqrt (s.2 / ‖z - s.1‖^2) :=
    (sq_eq_sq_iff_eq_or_eq_neg).mp (hl.trans hs.symm)
  simp only [radial, Finset.mem_insert, Finset.mem_singleton]
  rcases hsign with hsign | hsign
  · left
    rw [hsign] at hv
    have := (sub_eq_iff_eq_add).mp hv
    simpa [add_comm] using this
  · right
    rw [hsign, neg_smul] at hv
    have := (sub_eq_iff_eq_add).mp hv
    simpa [sub_eq_add_neg, add_comm] using this

end
end Lumii.PlaneCut
