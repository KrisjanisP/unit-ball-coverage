import Lumii.Localize.Windows

/-! A sorted stream split into a carried deque and an unread suffix. -/

namespace Lumii.Localize
noncomputable section
open scoped Classical

variable {I : Type}

theorem queue_step (v : I → ℝ) (Q M : List I) {i : I} {L : List I}
    (he : Q ++ M = i :: L) (hs : (i :: L).Pairwise (fun a b => v a ≤ v b))
    (hq : ∀ x ∈ Q, v x ≤ v i + 4) :
    let read := M.takeWhile (fun x => decide (v x ≤ v i + 4))
    let left := M.dropWhile (fun x => decide (v x ≤ v i + 4))
    let kept := (Q ++ read).dropWhile (fun x => decide (v x ≤ v i + 2))
    Q ++ read = front v i L ∧ kept ++ left = rest v i L ∧
      (∀ x ∈ kept, v i + 2 < v x ∧ v x ≤ v i + 4) ∧
      (∀ x ∈ left, v i + 4 < v x) ∧
      (∀ y T, rest v i L = y :: T → ∀ x ∈ kept, v x ≤ v y + 4) ∧
      (∀ y T, rest v i L = y :: T → v i + 2 < v y) := by
  intro read left kept
  have ht : Q.takeWhile (fun x => decide (v x ≤ v i + 4)) = Q :=
    List.takeWhile_eq_self_iff.mpr fun x hx => decide_eq_true (hq x hx)
  have hf : Q ++ read = front v i L := by
    calc
      _ = (Q ++ M).takeWhile (fun x => decide (v x ≤ v i + 4)) := by
        rw [List.takeWhile_append, ht, ite_eq_left rfl]
      _ = front v i L := by
        rw [he, List.takeWhile_cons, ite_eq_left (decide_eq_true (by linarith))]
        rfl
  have hm : M.Pairwise (fun a b => v a ≤ v b) := by
    rw [← he] at hs
    exact (List.pairwise_append.mp hs).2.1
  have hl : ∀ x ∈ left, v i + 4 < v x := fun _ hx => drop_gt v _ hm hx
  have hleft : left.dropWhile (fun x => decide (v x ≤ v i + 2)) = left := by
    apply List.dropWhile_eq_self_iff.mpr
    intro h
    rw [decide_eq_true_eq]
    linarith [hl left[0] (List.getElem_mem h)]
  have hr : kept ++ left = rest v i L := by
    have hall : (Q ++ read) ++ left = i :: L := by
      rw [List.append_assoc, show read ++ left = M from List.takeWhile_append_dropWhile, he]
    calc
      _ = ((Q ++ read) ++ left).dropWhile (fun x => decide (v x ≤ v i + 2)) := by
        rw [List.dropWhile_append, hleft]
        change kept ++ left = if kept.isEmpty then left else kept ++ left
        cases kept <;> simp
      _ = rest v i L := by
        rw [hall, List.dropWhile_cons, ite_eq_left (decide_eq_true (by linarith))]
        rfl
  have hk : ∀ x ∈ kept, v i + 2 < v x ∧ v x ≤ v i + 4 := by
    intro x hx
    have hxr : x ∈ rest v i L := hr ▸ List.mem_append_left left hx
    have hxf : x ∈ front v i L := hf ▸ (List.dropWhile_sublist _).subset hx
    exact ⟨drop_gt v _ hs.of_cons hxr, front_le v hxf⟩
  have hnext : ∀ y T, rest v i L = y :: T → v i + 2 < v y := by
    intro y T hy
    have hy' : y ∈ rest v i L := by rw [hy]; exact List.mem_cons_self
    exact drop_gt v _ hs.of_cons hy'
  refine ⟨hf, hr, hk, hl, ?_, hnext⟩
  intro y T hy x hx
  linarith [(hk x hx).2, hnext y T hy]

theorem queue_shrinks (v : I → ℝ) (Q M : List I) {i : I} {L : List I}
    (he : Q ++ M = i :: L) :
    let read := M.takeWhile (fun x => decide (v x ≤ v i + 4))
    let left := M.dropWhile (fun x => decide (v x ≤ v i + 4))
    let kept := (Q ++ read).dropWhile (fun x => decide (v x ≤ v i + 2))
    (kept ++ left).length < (Q ++ M).length := by
  intro read left kept
  have hhead : ∃ T, Q ++ read = i :: T := by
    cases Q with
    | nil =>
      rw [List.nil_append] at he
      simp only [read, he, List.nil_append, List.takeWhile_cons,
        ite_eq_left (decide_eq_true (show v i ≤ v i + 4 by linarith))]
      exact ⟨_, rfl⟩
    | cons j Q =>
      obtain rfl : j = i := (List.cons.inj he).1
      exact ⟨_, rfl⟩
  obtain ⟨T, ht⟩ := hhead
  have hk : kept.length < (Q ++ read).length := by
    unfold kept
    rw [ht, List.dropWhile_cons, ite_eq_left (decide_eq_true (by linarith)), List.length_cons]
    exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)
  have hall : (Q ++ read) ++ left = Q ++ M := by
    rw [List.append_assoc, show read ++ left = M from List.takeWhile_append_dropWhile]
  rw [← hall, List.length_append, List.length_append]
  exact Nat.add_lt_add_right hk _

/-- Per call, record the newly read prefix and the whole emitted window.
The scan stops only when both the deque and the unread suffix are empty. -/
def queueScan (v : I → ℝ) (Q M : List I) : List (List I × List I) :=
  match _he : Q ++ M with
  | [] => []
  | i :: _ =>
    let read := M.takeWhile (fun x => decide (v x ≤ v i + 4))
    let left := M.dropWhile (fun x => decide (v x ≤ v i + 4))
    let kept := (Q ++ read).dropWhile (fun x => decide (v x ≤ v i + 2))
    (read, Q ++ read) :: queueScan v kept left
termination_by (Q ++ M).length
decreasing_by exact queue_shrinks v Q M _he

theorem queue_consumption (v : I → ℝ) (Q M : List I)
    (hs : (Q ++ M).Pairwise (fun a b => v a ≤ v b))
    (hq : ∀ i L, Q ++ M = i :: L → ∀ x ∈ Q, v x ≤ v i + 4) :
    (queueScan v Q M).map Prod.snd = windows v (Q ++ M) ∧
      (queueScan v Q M).flatMap Prod.fst = M ∧
      ((queueScan v Q M).map (fun p => p.1.length)).sum = M.length := by
  suffices h : (queueScan v Q M).map Prod.snd = windows v (Q ++ M) ∧
      (queueScan v Q M).flatMap Prod.fst = M by
    exact ⟨h.1, h.2, List.length_flatMap.symm.trans (congrArg List.length h.2)⟩
  generalize he : Q ++ M = S at hs hq ⊢
  induction S using windows.induct v generalizing Q M with
  | case1 =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he
    simp [queueScan, windows]
  | case2 i L ih =>
    obtain ⟨hf, hr, _, _, hnext, _⟩ := queue_step v Q M he hs (hq i L rfl)
    obtain ⟨hw, hm⟩ := ih _ _ hr (hs.sublist (rest_sublist v i L)) hnext
    rw [queueScan, he, windows]
    simp only [List.map_cons, List.flatMap_cons, hw, hm]
    exact ⟨by rw [hf], List.takeWhile_append_dropWhile⟩

end
end Lumii.Localize
