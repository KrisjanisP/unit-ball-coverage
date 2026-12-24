import Lumii.PlaneCut.Sort.Merge
import Lumii.PlaneCut.Batch

/-! List-based sparse event emission with a merge-sort comparison count. -/

namespace Lumii.PlaneCut.Sweep

open scoped Classical
noncomputable section

private def emitList {A : Type} (L : List A) (hits : A → Finset ℝ) : List (ℝ × A) :=
  L.flatMap fun a => (hits a).toList.map fun t => (t, a)

private theorem emitList_perm {A : Type} (L : List A) (hn : L.Nodup)
    (hits : A → Finset ℝ) : (emitList L hits).Perm (emitted (⟨L, hn⟩ : Finset A) hits) := by
  let S : Finset A := ⟨L, hn⟩
  have hp : L.Perm S.toList := Multiset.coe_eq_coe.mp (Finset.coe_toList S).symm
  exact hp.flatMap_right _

def timeLE {A : Type} (u v : ℝ × A) : Bool := decide (u.1 ≤ v.1)

private theorem sorted_run_nodup {A : Type} (L : List A) (hn : L.Nodup)
    (hits : A → Finset ℝ) : (Sort.run timeLE (emitList L hits)).1.Nodup := by
  rw [(Sort.run_spec _ _).1]
  exact ((List.mergeSort_perm _ _).trans (emitList_perm L hn hits)).nodup_iff.mpr
    (emitted_nodup (⟨L, hn⟩ : Finset A) hits)

/-- Emit from the input list, sort by time and pack equal-time runs. The counter
is the number of comparator calls made by the sort. -/
def batch {A : Type} (L : List A) (hn : L.Nodup) (hits : A → Finset ℝ) :
    List (ℝ × Finset A) × ℕ :=
  let r := Sort.run timeLE (emitList L hits)
  ((pack r.1 (sorted_run_nodup L hn hits)).val, r.2)

theorem sorted_mergeSort {A : Type} (xs : List (ℝ × A)) :
    (xs.mergeSort timeLE).Pairwise (fun a b => a.1 ≤ b.1) := by
  simpa only [timeLE, decide_eq_true_eq] using List.pairwise_mergeSort (le := timeLE)
    (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab)
      (of_decide_eq_true hbc)))
    (fun a b => by simpa only [timeLE, Bool.or_eq_true, decide_eq_true_eq] using le_total a.1 b.1)
    xs

private theorem mem_group_iff {A : Type} [DecidableEq A] (xs : List (ℝ × A))
    (hs : xs.Pairwise (fun a b => a.1 ≤ b.1)) {t : ℝ} {ks : Finset A}
    (hg : (t, ks) ∈ coalesce xs) (a : A) : a ∈ ks ↔ (t, a) ∈ xs := by
  have hn : ((coalesce xs).map Prod.fst).Nodup :=
    (coalesce_sorted xs hs).imp fun h => ne_of_lt h
  have hinj := (List.nodup_map_iff_inj_on (hn.of_map Prod.fst)).mp hn
  rw [← mem_coalesce]
  refine ⟨fun h => ⟨ks, hg, h⟩, ?_⟩
  rintro ⟨ks', hg', ha⟩
  have he : (t, ks) = (t, ks') := hinj _ hg _ hg' rfl
  simpa only [(Prod.mk.inj he).2] using ha

/-- Sorting by time suffices: ordering of records within a tie does not
affect the packed finite set. -/
theorem coalesce_eq_of_sorted_perm {A : Type} [DecidableEq A] {xs ys : List (ℝ × A)}
    (hx : xs.Pairwise (fun a b => a.1 ≤ b.1)) (hy : ys.Pairwise (fun a b => a.1 ≤ b.1))
    (hp : xs.Perm ys) : coalesce xs = coalesce ys := by
  have sub {us vs : List (ℝ × A)} (hu : us.Pairwise (fun a b => a.1 ≤ b.1))
      (hv : vs.Pairwise (fun a b => a.1 ≤ b.1)) (h : us.Perm vs) :
      coalesce us ⊆ coalesce vs := by
    rintro ⟨t, ks⟩ hg
    obtain ⟨a, ha⟩ := coalesce_groups_nonempty us (t, ks) hg
    obtain ⟨js, hj, _⟩ := (mem_coalesce vs t a).mpr (h.mem_iff.mp
      ((mem_group_iff us hu hg a).mp ha))
    have he : ks = js := Finset.ext fun b =>
      (mem_group_iff us hu hg b).trans (h.mem_iff.trans (mem_group_iff vs hv hj b).symm)
    simpa only [he] using hj
  have sx := coalesce_sorted xs hx
  have sy := coalesce_sorted ys hy
  have nx : ((coalesce xs).map Prod.fst).Nodup := sx.imp fun h => ne_of_lt h
  have ny : ((coalesce ys).map Prod.fst).Nodup := sy.imp fun h => ne_of_lt h
  refine List.Perm.eq_of_pairwise (le := fun a b => a.1 < b.1)
    (fun _ _ _ _ h h' => (lt_asymm h h').elim) (List.pairwise_map.mp sx) (List.pairwise_map.mp sy) ?_
  exact (List.perm_ext_iff_of_nodup (nx.of_map Prod.fst) (ny.of_map Prod.fst)).mpr
    (fun _ => ⟨fun h => sub hx hy hp h, fun h => sub hy hx hp.symm h⟩)

private theorem emitList_length_le {A : Type} (L : List A) (hits : A → Finset ℝ)
    (hs : ∀ a, (hits a).card ≤ 2) : (emitList L hits).length ≤ 2 * L.length := by
  induction L with
  | nil => simp [emitList]
  | cons a L ih =>
    simpa [emitList, Nat.mul_succ, Nat.add_comm] using Nat.add_le_add (hs a) ih

theorem batch_spec {A : Type} (L : List A) (hn : L.Nodup) (hits : A → Finset ℝ)
    (hs : ∀ a, (hits a).card ≤ 2) :
    (batch L hn hits).1 = sortedGroups (⟨L, hn⟩ : Finset A) hits ∧
      (batch L hn hits).2 ≤ 2 * L.length * Nat.clog 2 (2 * L.length) := by
  have hr := Sort.run_spec timeLE (emitList L hits)
  constructor
  · unfold batch
    dsimp only
    rw [(pack _ _).property, hr.1, sortedGroups_eq_coalesce]
    exact coalesce_eq_of_sorted_perm (sorted_mergeSort _) (sorted_mergeSort _)
      ((List.mergeSort_perm _ _).trans
        ((emitList_perm L hn hits).trans (List.mergeSort_perm _ _).symm))
  · have hl := emitList_length_le L hits hs
    exact hr.2.trans (Nat.mul_le_mul hl (Nat.clog_mono_right 2 hl))

end
end Lumii.PlaneCut.Sweep
