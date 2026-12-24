import Lumii.Localize.Windows

/-! Grouping records preserves the sequence of windows and never splits a tie. -/

namespace Lumii.Localize

private theorem head_key_le {I : Type} (v : I → ℝ) {a x : I} {L : List I}
    (h : (a :: L).Pairwise (fun i j => v i ≤ v j)) (hx : x ∈ a :: L) :
    v a ≤ v x := by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact le_rfl
  · exact (List.pairwise_cons.mp h).1 _ hx

theorem grouped_windows {I R : Type} [DecidableEq R] (f : I → R) (k : R → ℝ)
    (L : List I) (M : List R) (hL : L.Pairwise (fun i j => k (f i) ≤ k (f j)))
    (hM : M.Pairwise (fun i j => k i ≤ k j)) (he : (L.map f).toFinset = M.toFinset) :
    (windows (k ∘ f) L).map (fun X => (X.map f).toFinset) =
      (windows k M).map List.toFinset := by
  induction L using windows.induct (k ∘ f) generalizing M with
  | case1 =>
    have h : M = [] := (List.toFinset_eq_empty_iff M).mp he.symm
    simp [h, windows]
  | case2 i L ih =>
    have hm (r : R) : r ∈ (i :: L).map f ↔ r ∈ M := by
      rw [← List.mem_toFinset, he, List.mem_toFinset]
    have hi := (hm (f i)).mp (List.mem_map.mpr ⟨i, List.mem_cons_self, rfl⟩)
    cases M with
    | nil => exact absurd hi List.not_mem_nil
    | cons j M =>
      have hkey : k (f i) = k j := by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((hm j).mpr List.mem_cons_self)
        exact le_antisymm (head_key_le (k ∘ f) hL hx) (head_key_le k hM hi)
      simp only [windows, List.map_cons, List.cons.injEq]
      constructor
      · ext r
        rw [List.mem_toFinset, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩
          apply mem_front k hM ((hm _).mp (List.mem_map.mpr
            ⟨x, (front_sublist (k ∘ f) i L).subset hx, rfl⟩))
          rw [← hkey]
          exact front_le (k ∘ f) hx
        · intro hr
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((hm r).mpr ((front_sublist k j M).subset hr))
          refine ⟨x, mem_front (k ∘ f) hL hx ?_, rfl⟩
          simpa only [Function.comp_apply, hkey] using front_le k hr
      · apply ih _ (hL.sublist (rest_sublist (k ∘ f) i L)) (hM.sublist (rest_sublist k j M))
        ext r
        rw [List.mem_toFinset, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩
          apply mem_rest k ((hm _).mp (List.mem_map.mpr
            ⟨x, (rest_sublist (k ∘ f) i L).subset hx, rfl⟩))
          rw [← hkey]
          exact drop_gt (k ∘ f) (k (f i) + 2) hL.of_cons hx
        · intro hr
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((hm r).mpr ((rest_sublist k j M).subset hr))
          refine ⟨x, mem_rest (k ∘ f) hx ?_, rfl⟩
          simpa only [Function.comp_apply, hkey] using drop_gt k (k j + 2) hM.of_cons hr

theorem grouped_strips {I R : Type} [DecidableEq R] (f : I → R) (k : R → ℝ)
    (L : List I) (M : List R) (hM : M.Pairwise (fun i j => k i ≤ k j))
    (he : (L.map f).toFinset = M.toFinset) :
    (strips (k ∘ f) L).map (fun X => (X.map f).toFinset) =
      (windows k M).map List.toFinset := by
  apply grouped_windows f k _ M (ordered_sorted (k ∘ f) L) hM
  rw [← he]
  ext r
  rw [List.mem_toFinset, List.mem_toFinset]
  exact ((ordered_perm (k ∘ f) L).map f).mem_iff

private theorem windows_tied {I : Type} (v : I → ℝ) (L : List I)
    (h : L.Pairwise (fun i j => v i ≤ v j)) {X : List I} (hX : X ∈ windows v L)
    {i j : I} (hi : i ∈ X) (hj : j ∈ L) (he : v i = v j) : j ∈ X := by
  induction L using windows.induct v with
  | case1 => exact absurd hj List.not_mem_nil
  | case2 a L ih =>
    rw [windows, List.mem_cons] at hX
    rcases hX with rfl | hX
    · apply mem_front v h hj
      rw [← he]
      exact front_le v hi
    · have hr := h.sublist (rest_sublist v a L)
      have hir := (windows_mem v _ hr hX).2.1.subset hi
      apply ih hr hX (mem_rest v hj ?_)
      rw [← he]
      exact drop_gt v (v a + 2) h.of_cons hir

theorem strips_tied {I : Type} (v : I → ℝ) (L : List I) {X : List I}
    (hX : X ∈ strips v L) {i j : I} (hi : i ∈ X) (hj : j ∈ L) (he : v i = v j) :
    j ∈ X :=
  windows_tied v _ (ordered_sorted v L) hX hi ((ordered_perm v L).mem_iff.mpr hj) he

end Lumii.Localize
