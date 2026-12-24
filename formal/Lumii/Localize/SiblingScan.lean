import Lumii.Localize.Sharing

/-! Build the shared child lists by scanning input prefixes once per distinct parent. -/

open Lumii.SphereChart
namespace Lumii.Localize.Implicit
noncomputable section
open scoped Classical

variable {n : ℕ} (B : Fin n → Space) (K : Axes) (j : Fin 3)

def prefixes (B : Fin n → Space) (K : Axes) : List (List ℝ) :=
  (List.finRange n).map (fun i => K.map fun k => B i k)

def pick (B : Fin n → Space) (K : Axes) (j : Fin 3) (t : List ℝ) :=
  (prefixes B (j :: K)).filter fun s => s.tail = t

def childrenList (B : Fin n → Space) (K : Axes) (j : Fin 3) (t : List ℝ) :=
  ordered (fun s => s.headD 0) (pick B K j t).dedup

theorem prefixes_length : (prefixes B K).length = n := by
  simp [prefixes]

theorem prefixes_set : (prefixes B K).toFinset = level B K := by
  ext s
  simp [prefixes, level, List.mem_finRange]

theorem childrenList_eq (t : List ℝ) : childrenList B K j t = siblings B K j t := by
  have hm (s) : s ∈ childrenList B K j t ↔ s ∈ siblings B K j t := by
    simp only [childrenList, siblings, (ordered_perm ..).mem_iff, List.mem_dedup,
      pick, List.mem_filter, decide_eq_true_eq, Finset.mem_toList, Finset.mem_filter,
      ← prefixes_set, List.mem_toFinset]
  have shape (s) (hs : s ∈ siblings B K j t) : s = s.headD 0 :: t := by
    rw [siblings, (ordered_perm ..).mem_iff, Finset.mem_toList, Finset.mem_filter] at hs
    obtain ⟨hs,ht⟩ := hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    rw [← ht]
    rfl
  refine List.Perm.eq_of_pairwise ?_ (ordered_sorted ..) (ordered_sorted ..) ?_
  · intro a b ha hb hab hba
    exact (shape a ((hm a).mp ha)).trans
      ((congrArg (fun x => x :: t) (le_antisymm hab hba)).trans (shape b hb).symm)
  · exact (List.perm_ext_iff_of_nodup
      ((ordered_perm ..).nodup_iff.mpr (List.nodup_dedup _))
      ((ordered_perm ..).nodup_iff.mpr (Finset.nodup_toList _))).mpr hm

theorem siblings_missing (t : List ℝ) (ht : t ∉ prefixes B K) :
    siblings B K j t = [] := by
  rw [← childrenList_eq, List.eq_nil_iff_forall_not_mem]
  intro s hs
  rw [childrenList, (ordered_perm ..).mem_iff, List.mem_dedup, pick, List.mem_filter,
    decide_eq_true_eq] at hs
  obtain ⟨hs,rfl⟩ := hs
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  exact ht (List.mem_map.mpr ⟨i,hi,rfl⟩)

theorem pick_total :
    ((prefixes B K).dedup.map (fun t => (pick B K j t).length)).sum ≤ n := by
  refine le_of_eq (Eq.trans ?_ ((List.sum_map_count_dedup_eq_length
    (prefixes B K)).trans (prefixes_length B K)))
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  let _ : BEq (List ℝ) := instBEqOfDecidableEq
  rw [pick, List.count_eq_length_filter, prefixes, prefixes, List.filter_map,
    List.filter_map, List.length_map, List.length_map]
  rfl

theorem siblings_total :
    ((prefixes B K).dedup.map (fun t => (siblings B K j t).length)).sum ≤ n := by
  rw [← List.sum_toFinset _ (List.nodup_dedup _), List.toFinset_dedup, prefixes_set]
  exact shared_size B K j

/-- Structural allowance for one level: initial parent deduplication, a scan per
parent, deduplication and sorting per pick, and a linear address scan per child. -/
theorem scan_work :
    (n+1)^2 + ((prefixes B K).dedup.map (fun t =>
      (n+1) * (1 + 2 * (pick B K j t).length + (siblings B K j t).length))).sum ≤
      5 * (n+1)^2 := by
  have hp := (List.dedup_sublist (prefixes B K)).length_le.trans_eq (prefixes_length B K)
  rw [List.sum_map_mul_left, List.sum_map_add, List.sum_map_add, List.sum_map_mul_left,
    List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
  calc
    _ ≤ (n+1)^2 + (n+1) * (4 * (n+1)) := by
      have h := pick_total B K j
      have h' := siblings_total B K j
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = _ := by ring

end
end Lumii.Localize.Implicit
