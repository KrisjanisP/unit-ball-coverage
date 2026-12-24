import Lumii.StereographicCaps

/-! A streaming spacing bound on sorted coordinates, without removing duplicates. -/

open Lumii.SphereChart

namespace Lumii.Tangent
noncomputable section

def step (h : ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  (x, if h.1 < x then min h.2 (x - h.1) else h.2)

def gap (xs : List ℝ) :=
  ((xs.mergeSort (fun a b => decide (a ≤ b))).foldl step (0, 1)).2

def radius (xs : List Plane) : ℝ :=
  min (gap (xs.map (fun x => x 0))) (gap (xs.map (fun x => x 1))) / 5

private theorem step_spec (x acc y : ℝ) (ha : 0 < acc) :
    0 < (step (x, acc) y).2 ∧ (step (x, acc) y).2 ≤ acc := by
  simp only [step]
  split
  · exact ⟨lt_min ha (sub_pos.mpr ‹x < y›), min_le_left _ _⟩
  · exact ⟨ha, le_rfl⟩

private theorem scan_spec (xs : List ℝ) (x acc : ℝ) (ha : 0 < acc)
    (hs : (x :: xs).Pairwise (· ≤ ·)) :
    0 < (xs.foldl step (x, acc)).2 ∧ (xs.foldl step (x, acc)).2 ≤ acc ∧
      ∀ u ∈ x :: xs, ∀ v ∈ x :: xs, u < v → (xs.foldl step (x, acc)).2 ≤ v - u := by
  induction xs generalizing x acc with
  | nil =>
      refine ⟨ha, le_rfl, ?_⟩
      intro u hu v hv huv
      rw [List.mem_singleton.mp hu, List.mem_singleton.mp hv] at huv
      exact (lt_irrefl _ huv).elim
  | cons y ys ih =>
      obtain ⟨hpos, hle⟩ := step_spec x acc y ha
      obtain ⟨hp, hm, hg⟩ := ih y _ hpos hs.of_cons
      refine ⟨hp, hm.trans hle, ?_⟩
      intro u hu v hv huv
      rcases List.mem_cons.mp hv with rfl | hv'
      · rcases List.mem_cons.mp hu with rfl | hu'
        · exact (lt_irrefl _ huv).elim
        · exact (not_lt_of_ge (List.rel_of_pairwise_cons hs hu') huv).elim
      rcases List.mem_cons.mp hu with hux | hu'
      · subst u
        have hxy : x ≤ y := List.rel_of_pairwise_cons hs List.mem_cons_self
        rcases hxy.eq_or_lt with rfl | hxy
        · exact hg _ List.mem_cons_self _ hv' huv
        have hyv : y ≤ v := by
          rcases List.mem_cons.mp hv' with rfl | hv''
          · exact le_rfl
          · exact List.rel_of_pairwise_cons hs.of_cons hv''
        have hstep : (step (x, acc) y).2 ≤ y - x := by
          simp [step, hxy]
        exact hm.trans (hstep.trans (sub_le_sub_right hyv _))
      · exact hg _ hu' _ hv' huv

-- The sentinel need not precede the first coordinate. Its only effect on the
-- initial bound is a possible decrease to a strictly positive value.
private theorem sorted_scan_spec (xs : List ℝ) (hs : xs.Pairwise (· ≤ ·)) :
    0 < (xs.foldl step (0, 1)).2 ∧
      ∀ u ∈ xs, ∀ v ∈ xs, u < v → (xs.foldl step (0, 1)).2 ≤ v - u := by
  cases xs with
  | nil => simp
  | cons x xs =>
      obtain ⟨hp, _, hg⟩ := scan_spec xs x _ (step_spec 0 1 x one_pos).1 hs
      exact ⟨hp, hg⟩

theorem gap_spec (xs : List ℝ) :
    0 < gap xs ∧ ∀ x ∈ xs, ∀ y ∈ xs, x < y → gap xs ≤ y - x := by
  obtain ⟨hp, hg⟩ := sorted_scan_spec _ (List.pairwise_mergeSort' (· ≤ ·) xs)
  exact ⟨hp, fun x hx y hy => hg x (List.mem_mergeSort.mpr hx) y (List.mem_mergeSort.mpr hy)⟩

theorem radius_pos (xs : List Plane) : 0 < radius xs := by
  exact div_pos (lt_min (gap_spec _).1 (gap_spec _).1) (by norm_num)

theorem radius_sep (xs : List Plane) {x y : Plane} (hx : x ∈ xs) (hy : y ∈ xs)
    (hne : x ≠ y) : 4 * radius xs < dist x y := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, x i ≠ y i := by
    by_contra! h
    exact hne (PiLp.ext h)
  let coords := xs.map (fun z => z i)
  have hxi : x i ∈ coords := List.mem_map_of_mem hx
  have hyi : y i ∈ coords := List.mem_map_of_mem hy
  have habs : gap coords ≤ |x i - y i| := by
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
      exact (gap_spec coords).2 _ hxi _ hyi hlt
    · rw [abs_of_pos (sub_pos.mpr hgt)]
      exact (gap_spec coords).2 _ hyi _ hxi hgt
  have hnorm : |x i - y i| ≤ dist x y := by
    simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (x - y) i)
  have hmin : 5 * radius xs ≤ gap coords := by
    unfold radius coords
    rw [mul_div_cancel₀ _ (by norm_num : (5 : ℝ) ≠ 0)]
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  exact (by linarith [radius_pos xs] : 4 * radius xs < 5 * radius xs).trans_le
    (hmin.trans (habs.trans hnorm))

end
end Lumii.Tangent
