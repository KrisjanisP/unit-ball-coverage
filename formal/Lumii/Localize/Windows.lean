import Lumii.Localize.Core

/-! Closed strips from the sorted scan. Lengths count occurrences, including ties. -/

namespace Lumii.Localize
noncomputable section
open scoped Classical

variable {I : Type}

theorem ordered_perm (v : I → ℝ) (L : List I) : (ordered v L).Perm L :=
  List.mergeSort_perm _ _

theorem ordered_sorted (v : I → ℝ) (L : List I) :
    (ordered v L).Pairwise (fun i j => v i ≤ v j) := by
  simpa only [ordered, decide_eq_true_eq] using List.pairwise_mergeSort
    (le := fun i j => decide (v i ≤ v j))
    (fun _ _ _ hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab)
      (of_decide_eq_true hbc)))
    (fun i j => by simpa only [Bool.or_eq_true, decide_eq_true_eq] using le_total (v i) (v j))
    L

theorem drop_gt (v : I → ℝ) (a : ℝ) {L : List I}
    (h : L.Pairwise (fun i j => v i ≤ v j)) {x : I}
    (hx : x ∈ L.dropWhile (fun j => decide (v j ≤ a))) : a < v x := by
  induction L with
  | nil => simp at hx
  | cons i L ih =>
    simp only [List.dropWhile_cons, decide_eq_true_eq] at hx
    split at hx
    · exact ih h.of_cons hx
    · rename_i hi
      apply lt_of_lt_of_le (lt_of_not_ge hi)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · exact (List.pairwise_cons.mp h).1 _ hx

theorem front_sublist (v : I → ℝ) (i : I) (L : List I) :
    (front v i L).Sublist (i :: L) :=
  (List.takeWhile_sublist _).cons_cons i

theorem rest_sublist (v : I → ℝ) (i : I) (L : List I) :
    (rest v i L).Sublist (i :: L) :=
  (List.dropWhile_sublist _).cons i

theorem front_le (v : I → ℝ) {i x : I} {L : List I}
    (hx : x ∈ front v i L) : v x ≤ v i + 4 := by
  rcases List.mem_cons.mp hx with rfl | hx
  · linarith
  · simpa only [decide_eq_true_eq] using List.mem_takeWhile_imp hx

theorem mem_front (v : I → ℝ) {i x : I} {L : List I}
    (h : (i :: L).Pairwise (fun i j => v i ≤ v j))
    (hx : x ∈ i :: L) (hle : v x ≤ v i + 4) : x ∈ front v i L := by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact List.mem_cons_self
  apply List.mem_cons_of_mem
  rw [← List.takeWhile_append_dropWhile (l := L) (p := fun j => decide (v j ≤ v i + 4)),
    List.mem_append] at hx
  exact hx.resolve_right fun hd => hle.not_gt (drop_gt v _ h.of_cons hd)

theorem mem_rest (v : I → ℝ) {i x : I} {L : List I}
    (hx : x ∈ i :: L) (hgt : v i + 2 < v x) : x ∈ rest v i L := by
  rcases List.mem_cons.mp hx with rfl | hx
  · linarith
  rw [← List.takeWhile_append_dropWhile (l := L) (p := fun j => decide (v j ≤ v i + 2)),
    List.mem_append] at hx
  apply hx.resolve_left
  intro ht
  apply hgt.not_ge
  simpa only [decide_eq_true_eq] using List.mem_takeWhile_imp ht

theorem windows_mem (v : I → ℝ) (L : List I)
    (h : L.Pairwise (fun i j => v i ≤ v j)) {X : List I} (hX : X ∈ windows v L) :
    X ≠ [] ∧ X.Sublist L ∧ ∃ a : ℝ, ∀ i ∈ X, a ≤ v i ∧ v i ≤ a + 4 := by
  induction L using windows.induct v with
  | case1 => simp [windows] at hX
  | case2 i L ih =>
    rw [windows, List.mem_cons] at hX
    rcases hX with rfl | hX
    · refine ⟨List.cons_ne_nil _ _, front_sublist v i L, v i, fun x hx => ⟨?_, front_le v hx⟩⟩
      rcases List.mem_cons.mp ((front_sublist v i L).subset hx) with rfl | hxl
      · exact le_rfl
      · exact (List.pairwise_cons.mp h).1 _ hxl
    · have hr := rest_sublist v i L
      obtain ⟨hne, hsub, hbox⟩ := ih (h.sublist hr) hX
      exact ⟨hne, hsub.trans hr, hbox⟩

theorem strips_mem (v : I → ℝ) (L : List I) {X : List I} (hX : X ∈ strips v L) :
    X ≠ [] ∧ X.Sublist (ordered v L) ∧ ∃ a : ℝ, ∀ i ∈ X, a ≤ v i ∧ v i ≤ a + 4 :=
  windows_mem v _ (ordered_sorted v L) hX

theorem strips_subset (v : I → ℝ) (L : List I) {X : List I} (hX : X ∈ strips v L) :
    X ⊆ L :=
  fun _ hx => (ordered_perm v L).mem_iff.mp ((strips_mem v L hX).2.1.subset hx)

theorem strips_nodup (v : I → ℝ) (L : List I) (hn : L.Nodup)
    {X : List I} (hX : X ∈ strips v L) : X.Nodup :=
  (strips_mem v L hX).2.1.nodup ((ordered_perm v L).nodup_iff.mpr hn)

theorem strips_length_le (v : I → ℝ) (L : List I) {X : List I} (hX : X ∈ strips v L) :
    X.length ≤ L.length :=
  (strips_mem v L hX).2.1.length_le.trans_eq (ordered_perm v L).length_eq

private theorem windows_cover (v : I → ℝ) (L : List I)
    (h : L.Pairwise (fun i j => v i ≤ v j)) (S : Finset I) (hne : S.Nonempty)
    (hsub : ∀ i ∈ S, i ∈ L) (hd : ∀ i ∈ S, ∀ j ∈ S, v i ≤ v j + 2) :
    ∃ X ∈ windows v L, ∀ i ∈ S, i ∈ X := by
  induction L using windows.induct v with
  | case1 =>
    obtain ⟨i, hi⟩ := hne
    exact absurd (hsub i hi) (List.not_mem_nil)
  | case2 i L ih =>
    rw [windows]
    by_cases hit : ∃ j ∈ S, v j ≤ v i + 2
    · obtain ⟨j, hj, hj'⟩ := hit
      refine ⟨front v i L, List.mem_cons_self, fun x hx => mem_front v h (hsub x hx) ?_⟩
      linarith [hd x hx j hj]
    · have hs : ∀ x ∈ S, x ∈ rest v i L :=
        fun x hx => mem_rest v (hsub x hx) (lt_of_not_ge fun hle => hit ⟨x, hx, hle⟩)
      obtain ⟨X, hX, hS⟩ := ih (h.sublist (rest_sublist v i L)) hs
      exact ⟨X, List.mem_cons_of_mem _ hX, hS⟩

theorem strips_cover (v : I → ℝ) (L : List I) (S : Finset I) (hne : S.Nonempty)
    (hsub : ∀ i ∈ S, i ∈ L) (hd : ∀ i ∈ S, ∀ j ∈ S, v i ≤ v j + 2) :
    ∃ X ∈ strips v L, ∀ i ∈ S, i ∈ X :=
  windows_cover v _ (ordered_sorted v L) S hne
    (fun i hi => (ordered_perm v L).mem_iff.mpr (hsub i hi)) hd

/- After two runs, every remaining key is strictly above the first window. -/
private def skipRun (v : I → ℝ) : List I → List I
  | [] => []
  | i :: L => rest v i L

private theorem skipRun_sublist (v : I → ℝ) (L : List I) : (skipRun v L).Sublist L := by
  cases L with
  | nil => exact List.Sublist.refl _
  | cons i L => exact rest_sublist v i L

private theorem two_runs_disjoint (v : I → ℝ) {i : I} {L : List I}
    (h : (i :: L).Pairwise (fun i j => v i ≤ v j)) :
    (front v i L).Disjoint (skipRun v (rest v i L)) := by
  have hr := h.sublist (rest_sublist v i L)
  cases he : rest v i L with
  | nil => exact List.disjoint_nil_right _
  | cons j R =>
    have hj : j ∈ rest v i L := by rw [he]; exact List.mem_cons_self
    have hgap := drop_gt v (v i + 2) h.of_cons hj
    rw [he] at hr
    refine List.disjoint_left.mpr fun x hx hx' => ?_
    have hgap' := drop_gt v (v j + 2) hr.of_cons (x := x) hx'
    linarith [front_le v hx]

/-- Charge the current window and the suffix after two runs to disjoint
sublist occurrences. The extra term on the right pays for one overlap. -/
private theorem windows_sum (v : I → ℝ) (L : List I)
    (h : L.Pairwise (fun i j => v i ≤ v j)) (f : List I → ℕ)
    (add : ∀ {A B T : List I}, A.Sublist T → B.Sublist T → A.Disjoint B →
      f A + f B ≤ f T) :
    ((windows v L).map f).sum ≤ f L + f (skipRun v L) := by
  induction L using windows.induct v with
  | case1 => simp [windows]
  | case2 i L ih =>
    have hr := rest_sublist v i L
    have htail := ih (h.sublist hr)
    have hstep := add (front_sublist v i L) ((skipRun_sublist v _).trans hr)
      (two_runs_disjoint v h)
    rw [windows, List.map_cons, List.sum_cons, skipRun]
    omega

private theorem disjoint_length_le {A B T : List I}
    (ha : A.Sublist T) (hb : B.Sublist T) (hd : A.Disjoint B) :
    A.length + B.length ≤ T.length := by
  let p := fun x => decide (x ∈ A)
  have hA : A.filter p = A := List.filter_eq_self.mpr fun _ hx => decide_eq_true hx
  have hB : B.filter (fun x => !p x) = B := by
    apply List.filter_eq_self.mpr
    intro x hx
    simp [p, List.disjoint_right.mp hd hx]
  have ha' := (ha.filter p).length_le
  have hb' := (hb.filter (fun x => !p x)).length_le
  rw [hA] at ha'
  rw [hB] at hb'
  have ht := (List.filter_append_perm p T).length_eq
  rw [List.length_append] at ht
  exact (Nat.add_le_add ha' hb').trans_eq ht

theorem windows_length_sum (v : I → ℝ) (L : List I)
    (h : L.Pairwise (fun i j => v i ≤ v j)) :
    ((windows v L).map List.length).sum ≤ 2 * L.length := by
  have hs := windows_sum v L h List.length disjoint_length_le
  have hle := (skipRun_sublist v L).length_le
  omega

theorem strips_length_sum (v : I → ℝ) (L : List I) :
    ((strips v L).map List.length).sum ≤ 2 * L.length := by
  simpa only [strips, (ordered_perm v L).length_eq] using
    windows_length_sum v _ (ordered_sorted v L)

theorem strips_multiplicity [DecidableEq I] (v : I → ℝ) (L : List I) (i : I) :
    ((strips v L).filter (fun X => decide (i ∈ X))).length ≤ 2 := by
  let f := fun X : List I => if i ∈ X then 1 else 0
  have hadd : ∀ {A B T : List I}, A.Sublist T → B.Sublist T → A.Disjoint B →
      f A + f B ≤ f T := by
    intro A B T ha hb hd
    by_cases hA : i ∈ A
    · simp [f, hA, ha.subset hA, List.disjoint_left.mp hd hA]
    by_cases hB : i ∈ B
    · simp [f, hA, hB, hb.subset hB]
    · simp [f, hA, hB]
  have he (U : List (List I)) :
      (U.filter (fun X => decide (i ∈ X))).length = (U.map f).sum := by
    induction U with
    | nil => rfl
    | cons X U ih =>
      by_cases hx : i ∈ X <;> simp [hx, ih, f, Nat.add_comm]
  rw [he]
  refine (windows_sum v _ (ordered_sorted v L) f hadd).trans ?_
  unfold f
  split_ifs <;> decide

end
end Lumii.Localize
