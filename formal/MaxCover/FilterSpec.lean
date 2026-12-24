import Lumii.Localize.Filter
import Lumii.Localize.Peeling

/-! Two large leaves keep all labels. Peeling keeps only the tangent pair. -/

namespace MaxCover.FilterSpec

open Lumii.Driver.Consensus Lumii.SphereChart Lumii.Localize
open scoped Classical

noncomputable def axis (x : ℝ) : Space := !₂[x,0,0]
noncomputable def v : Fin 3 → Space := ![axis 0, axis 3, axis 5]

/-- The first window stops at 4. The next starts at 3 and drops both rows
after emitting them, since 5 is exactly 3 + 2. -/
theorem family_eq : family v [0,1,2] = [[0,1],[1,2]] := by
  rw [family, show List.finRange 3 = [0,1,2] by decide]
  norm_num [leaves, strips, ordered, List.mergeSort.eq_3, List.MergeSort.Internal.splitInTwo,
    List.merge.eq_3, windows, front, rest, List.takeWhile_cons, List.dropWhile_cons, v, axis]

theorem large_eq : largeLeaves v [0,1,2] 1 = {{0,1},{1,2}} := by
  rw [largeLeaves, allLeaves, family_eq]
  norm_num [Finset.filter_insert, Finset.filter_singleton, Finset.card_insert_of_notMem]
  congr!

theorem union_eq : (largeLeaves v [0,1,2] 1).biUnion id = Finset.univ := by
  rw [large_eq]
  decide

private theorem dist_axis (x y : ℝ) : dist (axis x) (axis y) = |x - y| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, axis, Real.dist_eq]

theorem seed_hits : hits v 1 (axis 0) = {0} := by
  ext i
  rw [hits, Finset.mem_filter]
  fin_cases i <;> norm_num [v, dist_axis]

theorem midpoint_hits : hits v 1 (axis 4) = {1,2} := by
  ext i
  rw [hits, Finset.mem_filter]
  fin_cases i <;> norm_num [v, dist_axis]

theorem neighbors_eq :
    neighbors (overlap v 1) Finset.univ 0 = ∅ ∧
    neighbors (overlap v 1) Finset.univ 1 = {2} ∧
    neighbors (overlap v 1) Finset.univ 2 = {1} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> rw [neighbors, Finset.mem_filter] <;>
    fin_cases i <;> norm_num [overlap, v, dist_axis]

theorem first_peel : peel (overlap v 1) 1 Finset.univ = {1,2} := by
  ext i
  rw [peel, Finset.mem_filter]
  fin_cases i <;> norm_num [neighbors_eq.1, neighbors_eq.2.1, neighbors_eq.2.2]

theorem core_eq : core (overlap v 1) 1 = {1,2} := by
  apply Finset.Subset.antisymm
  · have sub (S) : peel (overlap v 1) 1 S ⊆ S := Finset.filter_subset _ _
    exact (sub _).trans ((sub _).trans first_peel.le)
  · have h := hits_clique v 1 (axis 4)
    rw [midpoint_hits] at h
    exact clique_subset_core h (by decide)

theorem no_three (x : Space) : (hits v 1 x).card ≤ 2 := by
  have miss : 0 ∉ hits v 1 x ∨ 1 ∉ hits v 1 x := by
    by_cases h : 0 ∈ hits v 1 x
    · right
      intro h1
      have hd := (hits_clique v 1 x 0 h 1 h1 (by decide)).2
      norm_num [v, dist_axis] at hd
    · exact Or.inl h
  apply Nat.le_of_lt_succ
  rcases miss with h | h <;> simpa using Finset.card_lt_univ_of_notMem h

end MaxCover.FilterSpec
