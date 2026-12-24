import Mathlib

/-! Emit sparse (parameter, key) records, sort by parameter and merge
adjacent ties. The full filter describes each resulting group in the
theorem only. The definition does not rescan the keys for each event. -/

namespace Lumii.PlaneCut.Sweep

noncomputable section

variable {K : Type*}

def emitted (S : Finset K) (hits : K → Finset ℝ) : List (ℝ × K) :=
  S.toList.flatMap fun k => (hits k).toList.map fun t => (t, k)

/-- Reference grouping for the proof of `pack`. -/
def coalesce [DecidableEq K] : List (ℝ × K) → List (ℝ × Finset K)
  | [] => []
  | (t, k) :: xs =>
    match coalesce xs with
    | [] => [(t, {k})]
    | (u, ks) :: gs =>
      if t = u then (u, insert k ks) :: gs
      else (t, {k}) :: (u, ks) :: gs

theorem emitted_mem (S : Finset K) (hits : K → Finset ℝ) (t : ℝ) (k : K) :
    (t, k) ∈ emitted S hits ↔ k ∈ S ∧ t ∈ hits k := by
  classical
  simp [emitted, List.mem_flatMap, List.mem_map, Prod.mk.injEq, and_comm]

theorem emitted_length (S : Finset K) (hits : K → Finset ℝ) :
    (emitted S hits).length = ∑ k ∈ S, (hits k).card := by
  classical
  simp [emitted, List.length_flatMap]

theorem emitted_nodup (S : Finset K) (hits : K → Finset ℝ) :
    (emitted S hits).Nodup := by
  classical
  unfold emitted
  apply List.nodup_flatMap.mpr
  constructor
  · intro k hk
    apply (List.nodup_map_iff (by intro a b h; exact Prod.mk.inj h |>.1)).mpr
    exact Finset.nodup_toList _
  · apply S.nodup_toList.imp
    intro a b hab
    apply List.disjoint_left.mpr
    intro p hp hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    obtain ⟨u, hu, he⟩ := List.mem_map.mp hq
    exact hab (Prod.mk.inj he).2.symm

theorem sorted_emitted_nodup (S : Finset K) (hits : K → Finset ℝ) :
    ((emitted S hits).mergeSort (fun a b => decide (a.1 ≤ b.1))).Nodup := by
  classical
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (emitted_nodup S hits)

theorem mem_coalesce [DecidableEq K] (xs : List (ℝ × K)) (t : ℝ) (k : K) :
    (∃ ks, (t, ks) ∈ coalesce xs ∧ k ∈ ks) ↔ (t, k) ∈ xs := by
  classical
  induction xs with
  | nil => simp [coalesce]
  | cons p xs ih =>
    rcases p with ⟨u, j⟩
    cases h : coalesce xs with
    | nil =>
      have hempty : (t, k) ∉ xs := by
        rw [← ih, h]
        simp
      simp [coalesce, h, hempty]
    | cons q gs =>
      rcases q with ⟨v, vs⟩
      by_cases huv : u = v
      · subst v
        simp only [coalesce, h, ↓reduceIte, List.mem_cons]
        rw [← ih, h]
        simp only [List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro ⟨ks, (⟨rfl, rfl⟩ | hmem), hk⟩
          · simp only [Finset.mem_insert] at hk
            rcases hk with rfl | hk
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨vs, Or.inl ⟨rfl, rfl⟩, hk⟩
          · exact Or.inr ⟨ks, Or.inr hmem, hk⟩
        · rintro (⟨rfl, rfl⟩ | ⟨ks, (⟨rfl, rfl⟩ | hmem), hk⟩)
          · exact ⟨insert k vs, Or.inl ⟨rfl, rfl⟩, Finset.mem_insert_self _ _⟩
          · exact ⟨insert j ks, Or.inl ⟨rfl, rfl⟩, Finset.mem_insert_of_mem hk⟩
          · exact ⟨ks, Or.inr hmem, hk⟩
      · simp only [coalesce, h, huv, ↓reduceIte, List.mem_cons]
        rw [← ih, h]
        simp only [List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro ⟨ks, (⟨rfl, rfl⟩ | hmem), hk⟩
          · exact Or.inl ⟨rfl, Finset.mem_singleton.mp hk⟩
          · exact Or.inr ⟨ks, hmem, hk⟩
        · rintro (⟨rfl, rfl⟩ | ⟨ks, hmem, hk⟩)
          · exact ⟨{k}, Or.inl ⟨rfl, rfl⟩, Finset.mem_singleton_self _⟩
          · exact ⟨ks, Or.inr hmem, hk⟩

/-- The proof that the emitted records are distinct lets the equal-time
branch prepend a key without searching the growing group for duplicates. -/
def pack [DecidableEq K] (xs : List (ℝ × K)) (hn : xs.Nodup) :
    {gs : List (ℝ × Finset K) // gs = coalesce xs} := by
  classical
  cases xs with
  | nil => exact ⟨[], rfl⟩
  | cons p xs =>
    rcases p with ⟨t, k⟩
    let tail := pack xs hn.tail
    have ht : tail.val = coalesce xs := tail.property
    cases h : tail.val with
    | nil =>
      refine ⟨[(t, {k})], ?_⟩
      simp [coalesce, ← ht, h]
    | cons q gs =>
      rcases q with ⟨u, ks⟩
      by_cases eq : t = u
      · subst u
        have hnot : k ∉ ks := by
          intro hk
          have hm : (t, k) ∈ xs :=
            (mem_coalesce xs t k).mp ⟨ks, by rw [← ht, h]; simp, hk⟩
          exact (List.nodup_cons.mp hn).1 hm
        refine ⟨(t, Finset.cons k ks hnot) :: gs, ?_⟩
        simp [coalesce, ← ht, h, Finset.cons_eq_insert]
      · refine ⟨(t, {k}) :: (u, ks) :: gs, ?_⟩
        simp [coalesce, ← ht, h, eq]

def sortedGroups (S : Finset K) (hits : K → Finset ℝ) : List (ℝ × Finset K) := by
  classical
  exact (pack ((emitted S hits).mergeSort (fun a b => decide (a.1 ≤ b.1)))
    (sorted_emitted_nodup S hits)).val

theorem sortedGroups_eq_coalesce (S : Finset K) (hits : K → Finset ℝ) :
    sortedGroups S hits =
      (by classical exact coalesce ((emitted S hits).mergeSort
        (fun a b => decide (a.1 ≤ b.1)))) := by
  classical
  exact (pack _ (sorted_emitted_nodup S hits)).property

theorem coalesce_groups_nonempty [DecidableEq K] (xs : List (ℝ × K)) :
    ∀ g ∈ coalesce xs, g.2.Nonempty := by
  classical
  induction xs with
  | nil => simp [coalesce]
  | cons p xs ih =>
    rcases p with ⟨u, j⟩
    cases h : coalesce xs with
    | nil => simp [coalesce, h]
    | cons q gs =>
      rcases q with ⟨v, vs⟩
      by_cases huv : u = v
      · simp only [coalesce, h, huv, ↓reduceIte, List.mem_cons]
        intro g hg
        rcases hg with rfl | hg
        · exact ⟨j, Finset.mem_insert_self _ _⟩
        · exact ih g (h ▸ List.mem_cons_of_mem _ hg)
      · simp only [coalesce, h, huv, ↓reduceIte, List.mem_cons]
        intro g hg
        rcases hg with rfl | hg
        · exact ⟨j, Finset.mem_singleton_self _⟩
        · exact ih g (h ▸ (List.mem_cons.mpr hg))

theorem coalesce_sorted [DecidableEq K] (xs : List (ℝ × K))
    (hs : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (coalesce xs |>.map Prod.fst).Pairwise (· < ·) := by
  classical
  induction xs with
  | nil => simp [coalesce]
  | cons p xs ih =>
    rcases p with ⟨u, j⟩
    have hs' := List.pairwise_cons.mp hs
    have hi := ih hs'.2
    cases h : coalesce xs with
    | nil => simp [coalesce, h]
    | cons q gs =>
      rcases q with ⟨v, vs⟩
      have hv : vs.Nonempty := coalesce_groups_nonempty xs (v, vs) (h ▸ List.mem_cons_self ..)
      obtain ⟨k, hk⟩ := hv
      have hv_mem : (v, k) ∈ xs := (mem_coalesce xs v k).mp ⟨vs, h ▸ List.mem_cons_self .., hk⟩
      have huvle : u ≤ v := hs'.1 (v, k) hv_mem
      by_cases huv : u = v
      · simp only [coalesce, h, huv, ↓reduceIte, List.map_cons]
        simpa [h] using hi
      · have huvlt : u < v := lt_of_le_of_ne huvle huv
        simp only [coalesce, h, huv, ↓reduceIte, List.map_cons, List.pairwise_cons]
        constructor
        · intro w hw
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact huvlt
          · have hvw : v < w := (List.pairwise_cons.mp (by simpa [h] using hi)).1 w hw
            exact lt_trans huvlt hvw
        · simpa [h] using hi

theorem sortedGroups_spec (S : Finset K) (hits : K → Finset ℝ) :
    ∃ ts : List ℝ, ts.Pairwise (· < ·) ∧
      (∀ t, t ∈ ts ↔ t ∈ S.biUnion hits) ∧
      sortedGroups S hits = ts.map (fun t => (t, S.filter fun k => t ∈ hits k)) := by
  classical
  rw [sortedGroups_eq_coalesce]
  let rs := (emitted S hits).mergeSort (fun a b => decide (a.1 ≤ b.1))
  let gs := coalesce rs
  let ts := gs.map Prod.fst
  have hrs : rs.Pairwise (fun a b => a.1 ≤ b.1) := by
    have hsort := List.pairwise_mergeSort
      (le := fun (a b : ℝ × K) => decide (a.1 ≤ b.1))
      (by
        intro a b c hab hbc
        exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (by
        intro a b
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total a.1 b.1)
      (emitted S hits)
    simpa only [rs, decide_eq_true_eq] using hsort
  have hs : ts.Pairwise (· < ·) := coalesce_sorted rs hrs
  have hn : ts.Nodup := hs.imp (fun h => ne_of_lt h)
  have hinj : ∀ a ∈ gs, ∀ b ∈ gs, a.1 = b.1 → a = b :=
    (List.nodup_map_iff_inj_on (hn.of_map Prod.fst)).mp hn
  have hmem (t : ℝ) (k : K) :
      (∃ ks, (t, ks) ∈ gs ∧ k ∈ ks) ↔ k ∈ S ∧ t ∈ hits k := by
    rw [mem_coalesce, (List.mergeSort_perm _ _).mem_iff, emitted_mem]
  have hshape (t : ℝ) (ks : Finset K) (hg : (t, ks) ∈ gs) :
      ks = S.filter (fun k => t ∈ hits k) := by
    ext k
    simp only [Finset.mem_filter]
    constructor
    · intro hk
      exact (hmem t k).mp ⟨ks, hg, hk⟩
    · intro hk
      obtain ⟨ks', hg', hk'⟩ := (hmem t k).mpr hk
      have heq : (t, ks) = (t, ks') := hinj _ hg _ hg' rfl
      cases heq
      exact hk'
  refine ⟨ts, hs, ?_, ?_⟩
  · intro t
    simp only [Finset.mem_biUnion]
    constructor
    · intro ht
      obtain ⟨⟨u, ks⟩, hg, ht⟩ := List.mem_map.mp ht
      simp only at ht
      subst u
      obtain ⟨k, hk⟩ := coalesce_groups_nonempty rs (t, ks) hg
      exact ⟨k, ((hmem t k).mp ⟨ks, hg, hk⟩).1,
        ((hmem t k).mp ⟨ks, hg, hk⟩).2⟩
    · rintro ⟨k, hk, ht⟩
      obtain ⟨ks, hg, _⟩ := (hmem t k).mpr ⟨hk, ht⟩
      exact List.mem_map.mpr ⟨(t, ks), hg, rfl⟩
  · change gs = (gs.map Prod.fst).map _
    rw [List.map_map]
    conv_lhs => rw [← List.map_id' gs]
    apply List.map_congr_left
    rintro ⟨t, ks⟩ hg
    simp only [Function.comp_apply]
    rw [hshape t ks hg]

end
end Lumii.PlaneCut.Sweep
