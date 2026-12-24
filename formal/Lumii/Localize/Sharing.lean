import Lumii.Localize.Trie
import Lumii.Localize.Queue

/-!
The child lists are shared. Each cursor supplies a source label and
addresses one list in the target trie. `runs` describes the views read
by the cursors, without requiring the translated lists to be copied.
-/

open Lumii.SphereChart
namespace Lumii.Localize.Implicit
noncomputable section
open scoped Classical

variable {n : ℕ} (p B : Fin n → Space) (K : Axes) (j : Fin 3)

def level (B : Fin n → Space) (K : Axes) : Finset (List ℝ) :=
  Finset.univ.image fun i => K.map fun k => B i k

def siblings (B : Fin n → Space) (K : Axes) (j : Fin 3) (t : List ℝ) :=
  ordered (fun s => s.headD 0) ((level B (j :: K)).filter fun s => s.tail = t).toList

theorem shared_size :
    ∑ t ∈ level B K, (siblings B K j t).length ≤ n := by
  let f := fun t => (level B (j :: K)).filter fun s => s.tail = t
  have hl (t) : (siblings B K j t).length = (f t).card :=
    (ordered_perm ..).length_eq.trans (Finset.length_toList _)
  have hd : (↑(level B K) : Set (List ℝ)).PairwiseDisjoint f := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun s hs ht => hab ?_
    exact (Finset.mem_filter.mp hs).2.symm.trans (Finset.mem_filter.mp ht).2
  simp_rw [hl]
  rw [← Finset.card_biUnion hd]
  have hsub : (level B K).biUnion f ⊆ level B (j :: K) := by
    intro s hs
    obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_filter.mp h).1
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (by simp))

def cursor (B : Fin n → Space) (K : Axes) (j : Fin 3) (u : Record n) :=
  (siblings B K j u.2).map (fun t => (u.1,t))

theorem mem_cursor (u v : Record n) :
    v ∈ cursor B K j u ↔ v ∈ children B K j u := by
  rw [cursor, List.mem_map, mem_children]
  simp only [siblings, (ordered_perm ..).mem_iff, Finset.mem_toList, Finset.mem_filter]
  constructor
  · rintro ⟨t,⟨ht,he⟩,rfl⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨Prod.ext rfl he, (u.1,i), rfl⟩
  · rintro ⟨rfl,e,rfl⟩
    exact ⟨_,⟨Finset.mem_image.mpr ⟨e.2,Finset.mem_univ _,rfl⟩,rfl⟩,rfl⟩

theorem cursor_sorted (u : Record n) :
    (cursor B K j u).Pairwise (fun a b => key p j a ≤ key p j b) := by
  unfold cursor
  apply List.pairwise_map.mpr
  refine (ordered_sorted ..).imp ?_
  intro a b hab
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hab _) (by norm_num)

def runs (B : Fin n → Space) (K : Axes) (j : Fin 3) (U : List (Record n)) :=
  U.map (cursor B K j)

/-- Every child occurs exactly once. Disjointness uses the full parent
record, including the source label even when two translated keys tie. -/
theorem runs_spec (U : List (Record n)) (hu : U.Nodup) :
    (runs B K j U).flatten.Nodup ∧
      (runs B K j U).flatten.toFinset = next B K j U.toFinset := by
  rw [runs, ← List.flatMap_def]
  constructor
  · refine List.nodup_flatMap.mpr ⟨fun u _ => ?_,hu.imp ?_⟩
    · exact List.Nodup.map (fun _ _ h => congrArg Prod.snd h)
        ((ordered_perm ..).nodup_iff.mpr (Finset.nodup_toList _))
    · intro u v h
      refine List.disjoint_left.mpr fun w hw hw' => Finset.disjoint_left.mp
        (disjoint_children B K j h) ((mem_cursor ..).mp hw) ((mem_cursor ..).mp hw')
  · ext v
    simp only [List.mem_toFinset, List.mem_flatMap, next, Finset.mem_biUnion, mem_cursor]

def emitted (p : Fin n → Space) (j : Fin 3) (M : List (Record n)) :=
  (queueScan (key p j) [] M).map Prod.snd

theorem merged_windows (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j)
    (U M : List (Record n)) (hu : U.Nodup)
    (hs : M.Pairwise (fun a b => key p j a ≤ key p j b))
    (hm : M.Perm (runs B K j U).flatten) :
    M.Nodup ∧ M.length = (next B K j U.toFinset).card ∧
    (queueScan (key p j) [] M).flatMap Prod.fst = M ∧
    (emitted p j M).map List.toFinset = roll p B K j U.toFinset ∧
    ((emitted p j M).map List.length).sum ≤ 2 * M.length ∧
    ∀ X ∈ emitted p j M, X.Nodup ∧ 0 < X.length ∧ X.length ≤ 6 * U.length := by
  obtain ⟨hn,he⟩ := runs_spec B K j U hu
  have hd := hm.nodup_iff.mpr hn
  have ht : M.toFinset = next B K j U.toFinset := by
    rw [← he]
    ext
    rw [List.mem_toFinset, List.mem_toFinset, hm.mem_iff]
  obtain ⟨hw,hq,_⟩ := queue_consumption (key p j) [] M hs (by simp)
  have hr := roll_merge p B K j U.toFinset M hs ht
  rw [List.nil_append] at hw
  rw [emitted, hw, hr]
  refine ⟨hd,(List.toFinset_card_of_nodup hd).symm.trans (congrArg Finset.card ht),
    hq,rfl,windows_length_sum _ _ hs,fun X hx => ?_⟩
  obtain ⟨hne,hsub,_⟩ := windows_mem _ _ hs hx
  have hX := hsub.nodup hd
  have hmem : X.toFinset ∈ roll p B K j U.toFinset := by
    rw [hr]
    exact List.mem_map_of_mem hx
  have hb := width_step p B K j hg U.toFinset hmem
  rw [List.toFinset_card_of_nodup hX, List.toFinset_card_of_nodup hu] at hb
  exact ⟨hX,List.length_pos_iff.mpr hne,hb⟩

end
end Lumii.Localize.Implicit
