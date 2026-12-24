import Lumii.OneCall.Transfer

/-! A spacing radius from adjacent gaps in the two sorted coordinate lists. -/

open Lumii.SphereChart Lumii.CapTransfer
open scoped Classical

namespace Lumii.OneCall
noncomputable section

private def adjacentGapFrom (acc prev : ℝ) : List ℝ → ℝ
  | [] => acc
  | x :: xs => adjacentGapFrom (min acc (x - prev)) x xs

private def adjacentGap : List ℝ → ℝ
  | [] => 1
  | x :: xs => adjacentGapFrom 1 x xs

private theorem adjacentGapFrom_spec (xs : List ℝ) (acc x : ℝ) (ha : 0 < acc)
    (hs : (x :: xs).Pairwise (· < ·)) :
    0 < adjacentGapFrom acc x xs ∧ adjacentGapFrom acc x xs ≤ acc ∧
      ∀ u ∈ x :: xs, ∀ v ∈ x :: xs, u < v → adjacentGapFrom acc x xs ≤ v - u := by
  induction xs generalizing acc x with
  | nil =>
      refine ⟨ha, le_rfl, ?_⟩
      intro u hu v hv huv
      rw [List.mem_singleton.mp hu, List.mem_singleton.mp hv] at huv
      exact (lt_irrefl _ huv).elim
  | cons y ys ih =>
      have hxy := List.rel_of_pairwise_cons hs (List.mem_cons_self (a := y) (l := ys))
      have hs' := hs.of_cons
      obtain ⟨hp, hm, hg⟩ := ih (min acc (y - x)) y (lt_min ha (sub_pos.mpr hxy)) hs'
      simp only [adjacentGapFrom]
      refine ⟨hp, hm.trans (min_le_left _ _), ?_⟩
      intro u hu v hv huv
      rcases List.mem_cons.mp hu with rfl | hu'
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact (lt_irrefl _ huv).elim
        have hyv : y ≤ v := by
          rcases List.mem_cons.mp hv with rfl | hv
          · exact le_rfl
          · exact (List.rel_of_pairwise_cons hs' hv).le
        exact hm.trans ((min_le_right _ _).trans (sub_le_sub_right hyv _))
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact (lt_asymm (List.rel_of_pairwise_cons hs hu') huv).elim
        · exact hg u hu' v hv huv

private theorem adjacentGap_spec (xs : List ℝ) (hs : xs.Pairwise (· < ·)) :
    0 < adjacentGap xs ∧
      ∀ u ∈ xs, ∀ v ∈ xs, u < v → adjacentGap xs ≤ v - u := by
  cases xs with
  | nil => simp [adjacentGap]
  | cons x xs =>
      obtain ⟨hp, _, hg⟩ := adjacentGapFrom_spec xs 1 x one_pos hs
      exact ⟨hp, hg⟩

private def sortedCoordinates (T : Finset Plane) (i : Fin 2) : List ℝ :=
  (T.image fun t => t i).sort (· ≤ ·)

private theorem sortedCoordinates_pairwise (T : Finset Plane) (i : Fin 2) :
    (sortedCoordinates T i).Pairwise (· < ·) := by
  unfold sortedCoordinates
  exact (Finset.pairwise_sort _ _).imp₂ (fun _ _ hle hne => lt_of_le_of_ne hle hne)
    (Finset.sort_nodup _ _)

private theorem mem_sortedCoordinates (T : Finset Plane) (i : Fin 2) {t : Plane}
    (ht : t ∈ T) : t i ∈ sortedCoordinates T i :=
  (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ ht)

/-- Take a fifth of the smaller adjacent gap from the two sorted coordinate
projections, using an initial gap of `1` for each scan. -/
def sortedRadius (T : Finset Plane) : ℝ :=
  min (adjacentGap (sortedCoordinates T 0)) (adjacentGap (sortedCoordinates T 1)) / 5

theorem sortedRadius_pos (T : Finset Plane) : 0 < sortedRadius T := by
  apply div_pos _ (by norm_num)
  exact lt_min
    (adjacentGap_spec _ (sortedCoordinates_pairwise T 0)).1
    (adjacentGap_spec _ (sortedCoordinates_pairwise T 1)).1

theorem sortedRadius_sep (T : Finset Plane) {t t' : Plane} (ht : t ∈ T) (ht' : t' ∈ T)
    (hne : t ≠ t') : 4 * sortedRadius T < dist t t' := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, t i ≠ t' i := by
    by_contra! h
    exact hne (PiLp.ext h)
  have hg := (adjacentGap_spec _ (sortedCoordinates_pairwise T i)).2
  have hx := mem_sortedCoordinates T i ht
  have hy := mem_sortedCoordinates T i ht'
  have habs : adjacentGap (sortedCoordinates T i) ≤ |t i - t' i| := by
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
      exact hg _ hx _ hy hlt
    · rw [abs_of_pos (sub_pos.mpr hgt)]
      exact hg _ hy _ hx hgt
  have hnorm : |t i - t' i| ≤ dist t t' := by
    simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (t - t') i)
  have hmin : 5 * sortedRadius T ≤ adjacentGap (sortedCoordinates T i) := by
    unfold sortedRadius
    rw [mul_div_cancel₀ _ (by norm_num : (5 : ℝ) ≠ 0)]
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  exact (by linarith [sortedRadius_pos T] : 4 * sortedRadius T < 5 * sortedRadius T).trans_le
    (hmin.trans (habs.trans hnorm))

theorem sorted_spacing {I : Type} [Fintype I] (a : I → Space) (b : I → ℝ) :
    spacing a b (sortedRadius (tipPoints a b)) :=
  ⟨sortedRadius_pos _, fun _ ht _ ht' hne => sortedRadius_sep _ ht ht' hne⟩

end
end Lumii.OneCall

