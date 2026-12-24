import Lumii.PlaneCut.Boundary

/-! Direct, bounded lists of raw circle and edge contacts. -/

open Lumii.SphereChart

namespace Lumii.PlaneCut.Direct
noncomputable section

theorem plane_eq_iff (p q : Plane) :
    p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

def planeDecEq : DecidableEq Plane :=
  fun p q => decidable_of_iff (p 0 = q 0 ∧ p 1 = q 1) (plane_eq_iff p q).symm

/-- At most two circle intersections, with a single entry at tangency. -/
def pair (a b : Key) : List Plane :=
  if a.1 0 = b.1 0 ∧ a.1 1 = b.1 1 then [] else
    let dx := b.1 0 - a.1 0
    let dy := b.1 1 - a.1 1
    let z := dx ^ 2 + dy ^ 2
    let t := (a.2 - b.2 + z) / (2 * z)
    let D := a.2 / z - t ^ 2
    if D < 0 then [] else
      let r := Real.sqrt D
      let cx := a.1 0 + t * dx
      let cy := a.1 1 + t * dy
      letI := planeDecEq
      [point (cx + r * (-dy)) (cy + r * dx),
        point (cx - r * (-dy)) (cy - r * dx)].dedup

private theorem point_add_perp (a d : Plane) (t r : ℝ) :
    point (a 0 + t * d 0 + r * (-d 1)) (a 1 + t * d 1 + r * d 0) =
      a + t • d + r • PlanarCandidates.perp d := by
  apply (plane_eq_iff _ _).2
  simp [point, PiLp.add_apply, PiLp.smul_apply, PlanarCandidates.perp]

private theorem point_sub_perp (a d : Plane) (t r : ℝ) :
    point (a 0 + t * d 0 - r * (-d 1)) (a 1 + t * d 1 - r * d 0) =
      a + t • d - r • PlanarCandidates.perp d := by
  apply (plane_eq_iff _ _).2
  simp [point, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PlanarCandidates.perp]

theorem pair_spec (a b : Key) :
    (pair a b).Nodup ∧ (pair a b).toFinset = PlanarCandidates.pairPoints a b ∧
      (pair a b).length ≤ 2 := by
  classical
  constructor
  · unfold pair
    split
    · simp
    · dsimp only
      split
      · simp
      · exact @List.nodup_dedup _ planeDecEq _
  constructor
  · ext p
    rw [List.mem_toFinset]
    simp only [pair, PlanarCandidates.pairPoints, ← plane_eq_iff a.1 b.1,
      norm_sq_plane, PiLp.sub_apply]
    split
    · simp
    · split
      · simp
      · rw [@List.mem_dedup _ planeDecEq]
        simp only [List.mem_cons, List.not_mem_nil, or_false,
          Finset.mem_insert, Finset.mem_singleton]
        rw [← point_add_perp, ← point_sub_perp]
        rfl
  · unfold pair
    split
    · simp
    · dsimp only
      split
      · simp
      · exact (@List.dedup_sublist _ planeDecEq _).length_le

/-- The two vertical roots, if real, filtered to the open wall. -/
def wall (x lo hi : ℝ) (k : Key) : List ℝ :=
  let dx := x - k.1 0
  let D := k.2 - dx ^ 2
  if D < 0 then [] else
    let r := Real.sqrt D
    ([k.1 1 + r, k.1 1 - r].filter fun t =>
      decide (lo < t ∧ t < hi ∧ dx ^ 2 + (t - k.1 1) ^ 2 = k.2)).dedup

theorem wall_spec (x lo hi : ℝ) (k : Key) :
    (wall x lo hi k).Nodup ∧ (wall x lo hi k).toFinset = wallContacts x lo hi k ∧
      (wall x lo hi k).length ≤ 2 := by
  classical
  constructor
  · unfold wall
    dsimp only
    split
    · simp
    · exact List.nodup_dedup _
  constructor
  · ext t
    rw [List.mem_toFinset]
    by_cases h : k.2 - (x - k.1 0) ^ 2 < 0
    · rw [mem_wallContacts_iff]
      simp only [wall, h, ite_true, List.not_mem_nil, false_iff]
      rintro ⟨_, ht⟩
      simp only [norm_sq_plane, PiLp.sub_apply, point,
        Matrix.cons_val_zero, Matrix.cons_val_one] at ht
      nlinarith [sq_nonneg (t - k.1 1)]
    · simp only [wall, h, ite_false, List.mem_dedup, List.mem_filter, List.mem_cons,
        List.not_mem_nil, or_false, decide_eq_true_eq, wallContacts, Finset.mem_filter,
        Finset.mem_insert, Finset.mem_singleton, Set.mem_Ioo, norm_sq_plane,
        PiLp.sub_apply, point, Matrix.cons_val_zero, Matrix.cons_val_one]
      tauto
  · unfold wall
    dsimp only
    split
    · simp
    · exact (List.dedup_sublist _).length_le.trans (List.length_filter_le _ _)

def arcOrdinate (s : Key) (u : Bool) (x : ℝ) : ℝ :=
  let D := s.2 - (x - s.1 0) ^ 2
  let r := if D < 0 then 0 else Real.sqrt D
  s.1 1 + (if u then 1 else -1) * r

theorem arcOrdinate_eq (s : Key) (u : Bool) (x : ℝ) :
    (arcPath s u x) 1 = arcOrdinate s u x := by
  by_cases h : s.2 - (x - s.1 0) ^ 2 < 0
  · simp [arcPath, point, arcOrdinate, h, Real.sqrt_eq_zero_of_nonpos h.le]
  · simp [arcPath, point, arcOrdinate, h]

/-- Pair intersections on the prescribed branch and in the open interval.
Equal keys have equal centres, so `pair` already excludes that case. -/
def arc (s : Key) (u : Bool) (lo hi : ℝ) (k : Key) : List ℝ :=
  (((pair s k).filter fun p =>
    decide (lo < p 0 ∧ p 0 < hi ∧ p 1 = arcOrdinate s u (p 0))).map
      (fun p => p 0)).dedup

theorem arc_spec (s : Key) (u : Bool) (lo hi : ℝ) (k : Key) :
    (arc s u lo hi k).Nodup ∧ (arc s u lo hi k).toFinset = arcContacts s u lo hi k ∧
      (arc s u lo hi k).length ≤ 2 := by
  classical
  refine ⟨List.nodup_dedup _, ?_, ?_⟩
  · ext t
    rw [List.mem_toFinset]
    by_cases h : s = k
    · subst k
      simp [arc, pair, arcContacts]
    · have hp (p : Plane) : p ∈ pair s k ↔ p ∈ PlanarCandidates.pairPoints s k := by
        rw [← (pair_spec s k).2.1, List.mem_toFinset]
      simp only [arc, List.mem_dedup, List.mem_map, List.mem_filter, decide_eq_true_eq,
        hp, arcContacts, h, ite_false, Finset.mem_image, Finset.mem_filter, Set.mem_Ioo]
      simp only [plane_eq_iff _ (arcPath s u _), arcOrdinate_eq]
      simp [arcPath, point, and_assoc, and_comm]
  · unfold arc
    refine (List.dedup_sublist _).length_le.trans ?_
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (pair_spec s k).2.2

end
end Lumii.PlaneCut.Direct
