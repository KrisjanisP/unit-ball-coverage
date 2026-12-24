import Lumii.Facet.Intervals
import Lumii.Facet.Walk

/-! Peripheral arc endpoints and the two central poles in clockwise traversal order. -/

namespace Lumii.Facet

open Lumii.SphereChart

noncomputable section

def enter (i : Fin 5) : ℝ := (peripheral_interval i).choose

def leave (i : Fin 5) : ℝ := (peripheral_interval i).choose_spec.choose

theorem neg_span_lt_enter (i : Fin 5) : -span < enter i :=
  (peripheral_interval i).choose_spec.choose_spec.1

theorem enter_lt_leave (i : Fin 5) : enter i < leave i :=
  (peripheral_interval i).choose_spec.choose_spec.2.1

theorem leave_lt_span (i : Fin 5) : leave i < span :=
  (peripheral_interval i).choose_spec.choose_spec.2.2.1

theorem ray_peripheral_closed (i : Fin 5) (s : ℝ) :
    dist (ray s) (peripheral i) ≤ 1 ↔ s ∈ Set.Icc (enter i) (leave i) :=
  (peripheral_interval i).choose_spec.choose_spec.2.2.2.1 s

theorem ray_peripheral_open (i : Fin 5) (s : ℝ) :
    dist (ray s) (peripheral i) < 1 ↔ s ∈ Set.Ioo (enter i) (leave i) :=
  (peripheral_interval i).choose_spec.choose_spec.2.2.2.2 s

theorem walk_peripheral_iff (i : Fin 5) (s : ℝ) :
    dist (walk s) (peripheral i) = 1 ↔ s ∈ Set.Icc (enter i) (leave i) :=
  (liftRay_support (norm_ray s) (some i)).trans (ray_peripheral_closed i s)

theorem walk_central_iff {s : ℝ} (hs : s ∈ walkRange) :
    ‖walk s‖ = 1 ↔ ∀ i : Fin 5, s ∉ Set.Ioo (enter i) (leave i) := by
  rw [walk, liftRay_central (norm_ray s)]
  constructor
  · intro h i hi
    exact (h (some i)).not_gt ((ray_peripheral_open i s).mpr hi)
  · rintro h (_ | i)
    · have hmem : ray s ∈ ray '' Set.Icc (-span) span := Set.mem_image_of_mem ray hs
      rw [ray_image] at hmem
      exact le_of_not_gt fun hd => hmem.2.not_gt ((added_strict_iff (norm_ray s)).mp hd)
    · exact le_of_not_gt fun hd => h i ((ray_peripheral_open i s).mp hd)

theorem ray_north_iff (s : ℝ) : ray s = pt 0 1 ↔ s = -1 := by
  rw [← show ray (-1) = pt 0 1 by norm_num [ray], ray_injective.eq_iff]

theorem ray_south_iff (s : ℝ) : ray s = pt 0 (-1) ↔ s = 1 := by
  rw [← show ray 1 = pt 0 (-1) by norm_num [ray], ray_injective.eq_iff]

private def sample : Fin 5 → ℝ := ![0, -3/4, -3, 3, 3/4]

private theorem sample_inside (i : Fin 5) : sample i ∈ Set.Ioo (enter i) (leave i) := by
  rw [← ray_peripheral_open, ← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1),
    dist_eq_norm, norm_sq_plane]
  fin_cases i <;> norm_num [sample, PiLp.sub_apply, ray, peripheral]

private theorem gap_outside {s : ℝ} (hs : s = -1 ∨ s = -1/3 ∨ s = 1/3 ∨ s = 1)
    (i : Fin 5) : s ∉ Set.Icc (enter i) (leave i) := by
  rw [← ray_peripheral_closed, not_le, ← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) dist_nonneg,
    dist_eq_norm, norm_sq_plane]
  rcases hs with rfl | rfl | rfl | rfl <;> fin_cases i <;>
    norm_num [PiLp.sub_apply, ray, peripheral]

private theorem gap_between {i j : Fin 5} {s : ℝ}
    (hs : s = -1 ∨ s = -1/3 ∨ s = 1/3 ∨ s = 1) (hi : sample i < s) (hj : s < sample j) :
    leave i < s ∧ s < enter j := by
  constructor
  · exact lt_of_not_ge fun h => gap_outside hs i ⟨((sample_inside i).1.trans hi).le, h⟩
  · exact lt_of_not_ge fun h => gap_outside hs j ⟨h, (hj.trans (sample_inside j).2).le⟩

private theorem north_gap : leave 2 < -1 ∧ -1 < enter 1 :=
  gap_between (.inl rfl) (by norm_num [sample]) (by norm_num [sample])

private theorem south_gap : leave 4 < 1 ∧ 1 < enter 3 :=
  gap_between (.inr (.inr (.inr rfl))) (by norm_num [sample]) (by norm_num [sample])

theorem leave_two_lt_neg_one : leave 2 < -1 := north_gap.1

theorem neg_one_lt_enter_one : -1 < enter 1 := north_gap.2

theorem leave_one_lt_enter_zero : leave 1 < enter 0 := by
  have h := gap_between (i := 1) (j := 0) (s := -1/3) (.inr (.inl rfl))
    (by norm_num [sample]) (by norm_num [sample])
  exact h.1.trans h.2

theorem leave_zero_lt_enter_four : leave 0 < enter 4 := by
  have h := gap_between (i := 0) (j := 4) (s := 1/3) (.inr (.inr (.inl rfl)))
    (by norm_num [sample]) (by norm_num [sample])
  exact h.1.trans h.2

theorem leave_four_lt_one : leave 4 < 1 := south_gap.1

theorem one_lt_enter_three : 1 < enter 3 := south_gap.2

/-- From the upper to the lower anchor, including the two central poles at -1 and 1. -/
theorem arc_order :
    -span < enter 2 ∧ enter 2 < leave 2 ∧ leave 2 < -1 ∧
    -1 < enter 1 ∧ enter 1 < leave 1 ∧ leave 1 < enter 0 ∧
    enter 0 < leave 0 ∧ leave 0 < enter 4 ∧ enter 4 < leave 4 ∧
    leave 4 < 1 ∧ 1 < enter 3 ∧ enter 3 < leave 3 ∧ leave 3 < span :=
  ⟨neg_span_lt_enter 2, enter_lt_leave 2, leave_two_lt_neg_one, neg_one_lt_enter_one,
    enter_lt_leave 1, leave_one_lt_enter_zero, enter_lt_leave 0, leave_zero_lt_enter_four,
    enter_lt_leave 4, leave_four_lt_one, one_lt_enter_three, enter_lt_leave 3, leave_lt_span 3⟩

private theorem walk_eq_ray_at_pole {s : ℝ} (hs : s = -1 ∨ s = 1) : walk s = ray s := by
  have hspan := one_lt_enter_three.trans ((enter_lt_leave 3).trans (leave_lt_span 3))
  have hr : s ∈ walkRange := by
    rcases hs with rfl | rfl <;> constructor <;> linarith
  have hn := (walk_central_iff hr).mpr fun i hi =>
    gap_outside (hs.imp_right fun h => .inr (.inr h)) i (Set.Ioo_subset_Icc_self hi)
  have he : radial (walk s) = ray s := radial_liftRay (norm_ray s)
  rwa [radial, hn, inv_one, one_smul] at he

theorem walk_north_iff (s : ℝ) : walk s = pt 0 1 ↔ s = -1 := by
  rw [← (ray_north_iff (-1)).mpr rfl, ← walk_eq_ray_at_pole (.inl rfl), walk_injective.eq_iff]

theorem walk_south_iff (s : ℝ) : walk s = pt 0 (-1) ↔ s = 1 := by
  rw [← (ray_south_iff 1).mpr rfl, ← walk_eq_ray_at_pole (.inr rfl), walk_injective.eq_iff]

end
end Lumii.Facet
