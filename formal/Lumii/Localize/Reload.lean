import Lumii.Driver.FlatRun

/-!
External input for a flat run. Visit just the four input piles, with one
memory write per word. This is a store transformation, not a primitive trace.
-/

namespace Lumii.Driver.Addressed.Primitive.Flat.Exchange
open PlaneCut.Ram.Rewrite

def reloadLanes : List Lane := [none, some 0, some 1, some 2]

def reloadPile (u : Stacks) (a : Lane) : List ℝ :=
  a.elim u.data ![u.left, u.right, u.aux]

/-- In each lane the bottom word goes to index zero. -/
def reloadWrites (u : Stacks) : List (ℕ × ℝ) :=
  reloadLanes.flatMap fun a =>
    (reloadPile u a).reverse.mapIdx fun j w => (cell a j, w)

/-- Ignore an out-of-range request. For a run every request is in range. -/
def writeCell {n : ℕ} (m : Fin n → ℝ) (p : ℕ × ℝ) : Fin n → ℝ :=
  if h : p.1 < n then Function.update m ⟨p.1,h⟩ p.2 else m

variable {r : ROM} {u v : Stacks} {t b : ℕ}

def reload (u : Stacks) (x : Store b) : Store b :=
  { x with
    reg := fun _ => 0
    top := fun a => (reloadPile u a).length
    mem := (reloadWrites u).foldl writeCell x.mem }

theorem reload_tmp (u : Stacks) (x : Store b) : (reload u x).tmp = x.tmp := rfl

theorem reload_addr (u : Stacks) (x : Store b) : (reload u x).addr = x.addr := rfl

theorem reloadWrites_length (u : Stacks) : (reloadWrites u).length = u.size := by
  simp only [reloadWrites, reloadLanes, List.flatMap_cons, List.flatMap_nil,
    List.length_append, List.length_mapIdx, List.length_reverse, List.length_nil,
    Nat.add_zero, ← Nat.add_assoc]
  rfl

theorem reloadWrites_nodup (u : Stacks) : ((reloadWrites u).map Prod.fst).Nodup := by
  rw [reloadWrites, List.map_flatMap, List.nodup_flatMap]
  constructor
  · intro a _
    apply List.pairwise_iff_getElem.mpr
    intro i j _ _ hij
    simp only [List.getElem_map, List.getElem_mapIdx, ne_eq, cell_eq]
    exact fun h => hij.ne h.2
  · have hd : reloadLanes.Nodup := by decide
    apply hd.pairwise_of_forall_ne
    intro a _ c _ hac i ha hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hc
    obtain ⟨j,_,rfl⟩ := List.mem_mapIdx.mp hp
    obtain ⟨k,_,rfl⟩ := List.mem_mapIdx.mp hq
    exact hac ((cell_eq a c j k).mp he.symm).1

private theorem fold_unwritten {n : ℕ} (ps : List (ℕ × ℝ)) (m : Fin n → ℝ)
    (i : Fin n) (hi : i.val ∉ ps.map Prod.fst) : ps.foldl writeCell m i = m i := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hi
    rw [List.foldl_cons, ih _ hi.2, writeCell]
    split
    · exact Function.update_of_ne (Fin.ne_of_val_ne hi.1) _ _
    · rfl

private theorem fold_written {n : ℕ} (ps : List (ℕ × ℝ)) (m : Fin n → ℝ)
    (i : Fin n) (w : ℝ) (hd : (ps.map Prod.fst).Nodup) (hi : (i.val,w) ∈ ps) :
    ps.foldl writeCell m i = w := by
  induction ps generalizing m with
  | nil => simp at hi
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [fold_unwritten ps _ i hd.1, writeCell, dite_eq_left i.isLt]
      exact Function.update_self _ _ _
    · exact ih _ hd.2 hi

theorem reload_mem_unwritten (u : Stacks) (x : Store b) (i : Fin (4*b))
    (hi : i.val ∉ (reloadWrites u).map Prod.fst) : (reload u x).mem i = x.mem i :=
  fold_unwritten _ x.mem i hi

theorem reload_mem_written (u : Stacks) (x : Store b) (i : Fin (4*b)) (w : ℝ)
    (hi : (i.val,w) ∈ reloadWrites u) : (reload u x).mem i = w :=
  fold_written _ x.mem i w (reloadWrites_nodup u) hi

private theorem reload_fits (h : Runs r u v t b) (a : Lane) :
    (reloadPile u a).length ≤ b :=
  (h.2.1 (fun _ => 0) (fun _ => 0) 0).2.1 a

theorem reloadWrites_lt (h : Runs r u v t b) (i : ℕ)
    (hi : i ∈ (reloadWrites u).map Prod.fst) : i < 4*b := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_mapIdx.mp ha
  rw [List.length_reverse] at hj
  exact cell_lt a (hj.trans_le (reload_fits h a))

private theorem reload_lane (a : Lane) : a ∈ reloadLanes := by
  cases a with
  | none => decide
  | some i => fin_cases i <;> decide

theorem reload_represents (h : Runs r u v t b) (x : Store b) :
    (reload u x).Represents (u.store 0 (fun _ => 0)) := by
  refine ⟨rfl, reload_fits h, ?_⟩
  apply congrArg (Logical.mk 0 (fun _ => 0))
  funext a
  let bank := ((reload u x).port 0).extend.bank
  change (List.range (reloadPile u a).length).reverse.map (fun j => bank.mem (cell a j)) =
    reloadPile u a
  apply List.reverse_injective
  rw [List.map_reverse, List.reverse_reverse]
  apply List.ext_getElem (by simp)
  intro j _ hj
  rw [List.getElem_map, List.getElem_range]
  have hj' : j < (reloadPile u a).length := by simpa using hj
  have hi := cell_lt a (hj'.trans_le (reload_fits h a))
  change (if h : cell a j < 4*b then (reload u x).mem ⟨cell a j,h⟩ else 0) = _
  rw [dite_eq_left hi]
  apply reload_mem_written
  exact List.mem_flatMap.mpr ⟨a, reload_lane a, List.mem_mapIdx.mpr ⟨j,hj,rfl⟩⟩

end Lumii.Driver.Addressed.Primitive.Flat.Exchange
