import Lumii.PlaneCut.Weighted.Emit

/-! Sparse sweep over ordered key and contact lists. -/

namespace Lumii.PlaneCut.Sweep

noncomputable section

variable {A : Type}

def emitStream (L : List A) (hits : A → List ℝ) : List (ℝ × A) :=
  L.flatMap fun a => (hits a).map fun t => (t, a)

/-- Pack adjacent equal times by prepending the key, without comparing keys. -/
def packStream : List (ℝ × A) → List (ℝ × List A)
  | [] => []
  | (t, a) :: xs =>
    match packStream xs with
    | [] => [(t, [a])]
    | (u, ks) :: gs =>
      if t = u then (u, a :: ks) :: gs else (t, [a]) :: (u, ks) :: gs

def adjustStream (f : A → ℝ → ℝ) (ks : List A) (x y s : ℝ) : ℝ :=
  s + (ks.map fun k => f k y - f k x).sum

def runStream (f : A → ℝ → ℝ) (hi : ℝ) :
    List (ℝ × List A) → ℝ → ℝ → (ℝ × ℝ) × ℕ
  | [], x, s => ((x, s), 0)
  | (t, ks) :: gs, x, s =>
    let y := mid t ((gs.head?.map Prod.fst).getD hi)
    let atEvent := adjustStream f ks x t s
    let after := adjustStream f ks x y s
    let tail := runStream f hi gs y after
    (best (best (x, s) (t, atEvent)) tail.1, 4 * ks.length + tail.2)

/-- Return the attaining point and score, the contribution count, and the
number of comparisons made by the sort. -/
def stream (L : List A) (hits : A → List ℝ) (f : A → ℝ → ℝ) (b lo hi : ℝ) :
    (ℝ × ℝ) × ℕ × ℕ :=
  let sorted := Sort.run timeLE (emitStream L hits)
  let gs := packStream sorted.1
  let x := mid lo ((gs.head?.map Prod.fst).getD hi)
  let s := b + (L.map fun k => f k x).sum
  let r := runStream f hi gs x s
  (r.1, L.length + r.2, sorted.2)

private theorem emitStream_perm (L : List A) (hn : L.Nodup)
    (hits : A → List ℝ) (H : A → Finset ℝ)
    (hh : ∀ a, (hits a).Nodup ∧ (hits a).toFinset = H a ∧ (hits a).length ≤ 2) :
    (emitStream L hits).Perm (emitted (⟨L, hn⟩ : Finset A) H) := by
  let S : Finset A := ⟨L, hn⟩
  have hp : L.Perm S.toList := Multiset.coe_eq_coe.mp (Finset.coe_toList S).symm
  refine (List.Perm.flatMap_left L ?_).trans (hp.flatMap_right _)
  intro a _
  exact ((hh a).2.1 ▸ List.toFinset_toList (hh a).1).symm.map (fun t => (t, a))

private theorem emitStream_length_le (L : List A) (hits : A → List ℝ)
    (hh : ∀ a, (hits a).length ≤ 2) : (emitStream L hits).length ≤ 2 * L.length := by
  induction L with
  | nil => simp [emitStream]
  | cons a L ih =>
    simpa [emitStream, Nat.mul_succ, Nat.add_comm] using Nat.add_le_add (hh a) ih

private def groupSet [DecidableEq A] (g : ℝ × List A) : ℝ × Finset A :=
  (g.1, g.2.toFinset)

private theorem packStream_spec [DecidableEq A] (xs : List (ℝ × A)) (hn : xs.Nodup) :
    (packStream xs).map groupSet = coalesce xs ∧
      ∀ g ∈ packStream xs, g.2.Nodup := by
  induction xs with
  | nil => simp [packStream, coalesce]
  | cons p xs ih =>
    rcases p with ⟨t, a⟩
    obtain ⟨he, hall⟩ := ih hn.tail
    cases h : packStream xs with
    | nil => simp [packStream, coalesce, ← he, h, groupSet]
    | cons g gs =>
      rcases g with ⟨u, ks⟩
      rw [h] at hall
      by_cases htu : t = u
      · subst u
        have hnot : a ∉ ks := by
          intro ha
          apply (List.nodup_cons.mp hn).1
          apply (mem_coalesce xs t a).mp
          exact ⟨ks.toFinset, by rw [← he, h]; simp [groupSet], List.mem_toFinset.mpr ha⟩
        simp only [packStream, coalesce, ← he, h, List.map_cons, groupSet, ↓reduceIte,
          List.toFinset_cons]
        refine ⟨True.intro, ?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact List.nodup_cons.mpr ⟨hnot, hall (t, ks) (List.mem_cons_self ..)⟩
        · exact hall _ (List.mem_cons_of_mem _ hv)
      · simp only [packStream, coalesce, ← he, h, List.map_cons, groupSet, ite_eq_right htu]
        refine ⟨by simp, ?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact List.nodup_singleton _
        · exact hall _ hv

private theorem head_groupSet [DecidableEq A] (gs : List (ℝ × List A)) (hi : ℝ) :
    (((gs.map groupSet).head?).map Prod.fst).getD hi =
      (gs.head?.map Prod.fst).getD hi := by
  cases gs <;> rfl

private theorem adjustStream_eq [DecidableEq A] (f : A → ℝ → ℝ)
    (ks : List A) (hn : ks.Nodup) (x y s : ℝ) :
    adjustStream f ks x y s = adjust f ks.toFinset x y s := by
  unfold adjustStream adjust
  rw [List.sum_toFinset _ hn]

private theorem runStream_spec [DecidableEq A] (f : A → ℝ → ℝ) (hi : ℝ)
    (gs : List (ℝ × List A)) (hg : ∀ g ∈ gs, g.2.Nodup) (x s : ℝ) :
    (runStream f hi gs x s).1 = run f hi (gs.map groupSet) x s ∧
      (runStream f hi gs x s).2 = evaluations (gs.map groupSet) := by
  induction gs generalizing x s with
  | nil => simp [runStream, run, evaluations]
  | cons g gs ih =>
    rcases g with ⟨t, ks⟩
    have hn : ks.Nodup := hg _ (List.mem_cons_self ..)
    have ht : ∀ g ∈ gs, g.2.Nodup := fun g hm => hg g (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons, groupSet, runStream, run, head_groupSet,
      adjustStream_eq f ks hn, (ih ht _ _).1, (ih ht _ _).2, evaluations,
      List.toFinset_card_of_nodup hn, and_self]

theorem stream_spec (L : List A) (hn : L.Nodup) (hits : A → List ℝ) (H : A → Finset ℝ)
    (hh : ∀ a, (hits a).Nodup ∧ (hits a).toFinset = H a ∧ (hits a).length ≤ 2)
    (f : A → ℝ → ℝ) (b lo hi : ℝ) :
    let S : Finset A := ⟨L, hn⟩
    let G := sortedGroups S H
    (stream L hits f b lo hi).1 = start S f b lo hi G ∧
      (stream L hits f b lo hi).2.1 = L.length + evaluations G ∧
      (stream L hits f b lo hi).2.2 ≤ 2 * L.length * Nat.clog 2 (2 * L.length) := by
  classical
  dsimp only
  let S : Finset A := ⟨L, hn⟩
  let xs := emitStream L hits
  let sr := Sort.run timeLE xs
  let gs := packStream sr.1
  have hr := Sort.run_spec timeLE xs
  have hp : sr.1.Perm (emitted S H) :=
    hr.1 ▸ (List.mergeSort_perm _ _).trans (emitStream_perm L hn hits H hh)
  obtain ⟨he, hg⟩ := packStream_spec sr.1 (hp.nodup_iff.mpr (emitted_nodup S H))
  have hG : gs.map groupSet = sortedGroups S H := by
    rw [show gs.map groupSet = coalesce sr.1 from he, hr.1, sortedGroups_eq_coalesce]
    exact coalesce_eq_of_sorted_perm (sorted_mergeSort xs) (sorted_mergeSort (emitted S H))
      ((List.mergeSort_perm _ _).trans
        ((emitStream_perm L hn hits H hh).trans (List.mergeSort_perm _ _).symm))
  let x := mid lo ((gs.head?.map Prod.fst).getD hi)
  let s := b + (L.map fun k => f k x).sum
  change (runStream f hi gs x s).1 = start S f b lo hi (sortedGroups S H) ∧
    L.length + (runStream f hi gs x s).2 = L.length + evaluations (sortedGroups S H) ∧
    sr.2 ≤ _
  have hs : s = score S f b x := by
    change b + (L.map fun k => f k x).sum = b + ∑ k ∈ S, f k x
    rw [show S = L.toFinset from List.toFinset_eq hn, List.sum_toFinset _ hn]
  have hl := emitStream_length_le L hits fun a => (hh a).2.2
  obtain ⟨hv, hc⟩ := runStream_spec f hi gs hg x s
  refine ⟨?_, by rw [hc, hG], hr.2.trans (Nat.mul_le_mul hl (Nat.clog_mono_right 2 hl))⟩
  rw [hv, hs, ← hG]
  unfold start
  rw [head_groupSet]

end
end Lumii.PlaneCut.Sweep
