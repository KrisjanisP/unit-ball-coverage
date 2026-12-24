import Lumii.Localize.Directory
import Lumii.Localize.AddressTree

/-! Symbolic regressions for shared slices and addressed target records. -/

namespace MaxCover.AddressSpec

open Lumii.SphereChart Lumii.Localize Lumii.Localize.Implicit
open Lumii.Localize.Implicit.Addressed

private def store : Slice.Store ℕ :=
  Slice.build [4,1,4,0,1] fun
    | 4 => [40,41]
    | 1 => [10,11,12]
    | _ => []

/-- The first slice ends at pool index 2, where the empty slice and the
second nonempty slice both start. Neither boundary may leak the next value. -/
theorem shared_slices :
    store.dir.size = 5 ∧ store.pool.size = 5 ∧
      store.dir[0]? = some (0,2) ∧ store.dir[2]? = store.dir[0]? ∧
      store.dir[1]? = some (2,3) ∧ store.dir[4]? = store.dir[1]? ∧
      store.dir[3]? = some (2,0) ∧
      Slice.probe store 0 0 = some 40 ∧ Slice.probe store 2 1 = some 41 ∧
      Slice.probe store 1 0 = some 10 ∧ Slice.probe store 4 2 = some 12 ∧
      Slice.probe store 0 2 = none ∧ Slice.probe store 3 0 = none ∧
      Slice.probe store 5 0 = none := by
  decide

noncomputable section
open scoped Classical

private def B : Fin 3 → Space :=
  ![WithLp.toLp 2 ![0,0,6], WithLp.toLp 2 ![0,0,0], WithLp.toLp 2 ![0,3,0]]

private theorem parent_paths : prefixes B [1,0] = [[0,0],[0,0],[3,0]] := by
  rw [prefixes, show List.finRange 3 = [0,1,2] by decide]
  rfl

private theorem child_paths : prefixes B [2,1,0] = [[6,0,0],[0,0,0],[0,3,0]] := by
  rw [prefixes, show List.finRange 3 = [0,1,2] by decide]
  rfl

private theorem ordered_children :
    siblings B [1,0] 2 [0,0] = [[0,0,0],[6,0,0]] := by
  have h : (pick B [1,0] 2 [0,0]).dedup = [[6,0,0],[0,0,0]] := by
    norm_num [pick, child_paths, List.dedup_cons_of_notMem]
  rw [← childrenList_eq, childrenList, h]
  have hp := (ordered_perm (fun s : List ℝ => s.headD 0) [[6,0,0],[0,0,0]]).trans
    (List.Perm.swap _ _ [])
  refine hp.eq_of_pairwise ?_ (ordered_sorted ..) ?_
  · intro a b ha hb hab hba
    rw [hp.mem_iff] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num at *
  · norm_num [List.pairwise_cons]

/-- The shared parent uses address 0. For every source, the increasing
child keys return target labels 1 then 0, not their offsets 0 then 1. -/
theorem reversed_labels (p : Fin 3 → Space) (i : Fin 3) :
    let u : Record 3 := (i,[0,0])
    let a : Tag 3 := ((i,[0,0,0]),1)
    let b : Tag 3 := ((i,[6,0,0]),0)
    let read := fetch (table B [1,0] 2) (stamp B [1,0] u)
    prefixes B [1,0] = [[0,0],[0,0],[3,0]] ∧ stamp B [1,0] u = (u,0) ∧
      key p 2 a.1 < key p 2 b.1 ∧
      read 0 = some a ∧ read 1 = some b ∧ read 2 = none ∧
      (read 0).map tip = some (i,1) ∧ (read 1).map tip = some (i,0) := by
  intro u a b read
  have hc : cursor B [1,0] 2 u = [a.1,b.1] := by
    simp only [cursor, u, ordered_children, List.map_cons, List.map_nil]
    rfl
  have ha : stamp B [2,1,0] a.1 = a := by
    norm_num [stamp, child_paths, a, List.idxOf_cons]
  have hb : stamp B [2,1,0] b.1 = b := by
    simp [stamp, child_paths, b]
  have h0 : read 0 = some a := by
    unfold read
    rw [fetch_stamp, hc]
    exact congrArg some ha
  have h1 : read 1 = some b := by
    unfold read
    rw [fetch_stamp, hc]
    exact congrArg some hb
  refine ⟨parent_paths, ?_, ?_, h0, h1, ?_, ?_, ?_⟩
  · simp [stamp, parent_paths, u]
  · norm_num [key, value, a, b]
    linarith
  · unfold read
    rw [fetch_stamp, hc]
    rfl
  · rw [h0]
    rfl
  · rw [h1]
    rfl

end
end MaxCover.AddressSpec
