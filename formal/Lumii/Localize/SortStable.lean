import Lumii.Localize.Core

/-!
Stability at the level of entire equal-key subsequences. In particular,
splitting a row into several records does not interleave it with a tied row.
-/

namespace Lumii.Localize.SortRows
noncomputable section

variable {I J : Type}

private def cmp (v : I → ℝ) (i j : I) := decide (v i ≤ v j)

private theorem trans (v : I → ℝ) (a b c : I) :
    cmp v a b = true → cmp v b c = true → cmp v a c = true := by
  simp only [cmp, decide_eq_true_eq]
  exact le_trans

private theorem total (v : I → ℝ) (a b : I) : (cmp v a b || cmp v b a) = true := by
  simpa only [cmp, Bool.or_eq_true, decide_eq_true_eq] using le_total (v a) (v b)

private theorem sorted (v : I → ℝ) (L : List I) :
    (ordered v L).Pairwise (fun i j => v i ≤ v j) := by
  change (L.mergeSort (cmp v)).Pairwise (fun i j => v i ≤ v j)
  simpa only [cmp, decide_eq_true_eq] using
    List.pairwise_mergeSort (trans v) (total v) L

private theorem constant_keys (v : I → ℝ) (r : ℝ) (L : List I)
    (h : ∀ i ∈ L, v i = r) : L.Pairwise (fun i j => v i ≤ v j) := by
  refine List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_
    (List.pairwise_of_forall (fun _ _ => trivial))
  intro i j hi hj _
  exact (h i hi).le.trans (h j hj).ge

private def atKey (v : I → ℝ) (r : ℝ) (i : I) := decide (v i = r)

private theorem stable (v : I → ℝ) (r : ℝ) (L : List I) :
    (ordered v L).filter (atKey v r) = L.filter (atKey v r) := by
  have h := constant_keys v r (L.filter (atKey v r)) (fun _ hi =>
    of_decide_eq_true (List.mem_filter.mp hi).2)
  have sub := List.sublist_mergeSort (trans v) (total v)
    (ys := L.filter (atKey v r)) (by simpa only [cmp, decide_eq_true_eq] using h)
    (List.filter_sublist (l := L))
  have hs := sub.filter (atKey v r)
  rw [List.filter_eq_self.mpr (fun _ hi => (List.mem_filter.mp hi).2)] at hs
  exact (hs.eq_of_length ((List.mergeSort_perm L (cmp v)).filter (atKey v r)).length_eq.symm).symm

private theorem head_le (v : I → ℝ) {a b : I} {L R : List I}
    (h : (a :: L).Pairwise (fun i j => v i ≤ v j))
    (he : (a :: L).filter (atKey v (v b)) = (b :: R).filter (atKey v (v b))) :
    v a ≤ v b := by
  have hb : b ∈ (a :: L).filter (atKey v (v b)) := by rw [he]; simp [atKey]
  rcases List.mem_cons.mp (List.mem_filter.mp hb).1 with rfl | hb
  · exact le_rfl
  · exact (List.pairwise_cons.mp h).1 _ hb

private theorem unique (v : I → ℝ) (L R : List I)
    (hl : L.Pairwise (fun i j => v i ≤ v j)) (hr : R.Pairwise (fun i j => v i ≤ v j))
    (he : ∀ r, L.filter (atKey v r) = R.filter (atKey v r)) : L = R := by
  induction L generalizing R with
  | nil =>
    cases R with
    | nil => rfl
    | cons b R => simpa [atKey] using he (v b)
  | cons a L ih =>
    cases R with
    | nil => simpa [atKey] using he (v a)
    | cons b R =>
      have hk := le_antisymm (head_le v hl (he (v b))) (head_le v hr (he (v a)).symm)
      have hab : a = b := by
        have h := he (v b)
        simp only [List.filter_cons, atKey, hk, decide_true, ite_true, List.cons.injEq] at h
        exact h.1
      subst b
      refine congrArg (List.cons a) (ih R (List.pairwise_cons.mp hl).2
        (List.pairwise_cons.mp hr).2 (fun r => ?_))
      have h := he r
      simp only [List.filter_cons] at h
      split at h
      · exact (List.cons.inj h).2
      · exact h

private theorem filter_blocks (v : I → ℝ) (w : J → ℝ) (f : I → List J)
    (hf : ∀ i, ∀ j ∈ f i, w j = v i) (r : ℝ) (L : List I) :
    (L.flatMap f).filter (atKey w r) = (L.filter (atKey v r)).flatMap f := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
    by_cases h : v i = r
    · have he : (f i).filter (atKey w r) = f i := List.filter_eq_self.mpr
        (fun j hj => decide_eq_true ((hf i j hj).trans h))
      rw [he, ite_eq_left (show atKey v r i = true from decide_eq_true h), List.flatMap_cons]
    · have he : (f i).filter (atKey w r) = [] := List.filter_eq_nil_iff.mpr
        (fun j hj hj' => h ((hf i j hj).symm.trans (of_decide_eq_true hj')))
      rw [he, ite_eq_right (show ¬ atKey v r i = true from fun h' => h (of_decide_eq_true h')),
        List.nil_append]

theorem ordered_flatMap (v : I → ℝ) (w : J → ℝ) (f : I → List J)
    (hf : ∀ i, ∀ j ∈ f i, w j = v i) (L : List I) :
    ordered w (L.flatMap f) = (ordered v L).flatMap f := by
  refine unique w _ _ (sorted w _) (List.pairwise_flatMap.mpr ⟨?_, ?_⟩) ?_
  · exact fun i _ => constant_keys w (v i) _ (hf i)
  · refine (sorted v L).imp ?_
    intro a b hab i hi j hj
    rwa [hf a i hi, hf b j hj]
  · intro r
    rw [stable, filter_blocks v w f hf, filter_blocks v w f hf, stable]

end
end Lumii.Localize.SortRows
