import Lumii.Driver.FlatRun

/-!
External output scan, in stack order from the top of each pile. Only the
four pointers and live memory cells are needed. This is not a primitive run.
-/

open Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver.Addressed.Primitive.Flat.Exchange

variable {b : ℕ}

private def readLane (x : Store b) (a : Lane) : List ℕ :=
  (List.range (x.top a)).reverse.map (cell a)

/-- Data, left, right, then auxiliary, using the actual store pointers. -/
def readAddresses (x : Store b) : List ℕ :=
  [none, some 0, some 1, some 2].flatMap (readLane x)

/-- The zero fallback is unreachable on represented stores. -/
def readback (x : Store b) : Stacks :=
  let pile := fun a => (readLane x a).map fun i =>
    if h : i < 4 * b then x.mem ⟨i, h⟩ else 0
  ⟨pile none, pile (some 0), pile (some 1), pile (some 2)⟩

variable {x : Store b} {v : Stacks} {w : Reg}

theorem readback_eq (h : x.Represents (v.store 0 w)) : readback x = v := by
  simp only [readback, readLane, List.map_map]
  exact congrArg (fun y : Logical =>
    (⟨y.piles none, y.piles (some 0), y.piles (some 1), y.piles (some 2)⟩ : Stacks)) h.2.2

theorem readAddresses_length (h : x.Represents (v.store 0 w)) :
    (readAddresses x).length = v.size := by
  rw [← readback_eq h]
  simp [readAddresses, readback, Quad.size, Nat.add_assoc]

theorem readAddresses_nodup (_h : x.Represents (v.store 0 w)) :
    (readAddresses x).Nodup := by
  have lanes : ([none, some 0, some 1, some 2] : List Lane).Nodup := by decide
  refine List.nodup_flatMap.mpr ⟨fun a _ => ?_, lanes.pairwise_of_forall_ne ?_⟩
  · exact List.Nodup.map (fun j k e => (cell_eq a a j k).mp e |>.2)
      (List.nodup_reverse.mpr List.nodup_range)
  · intro a _ c _ hac
    apply List.disjoint_left.mpr
    intro i hi hj
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨k, _, e⟩ := List.mem_map.mp hj
    exact hac ((cell_eq a c j k).mp e.symm).1

theorem readAddresses_lt (h : x.Represents (v.store 0 w)) {i : ℕ}
    (hi : i ∈ readAddresses x) : i < 4 * b := by
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  have ht : x.top a ≤ b := h.2.1 a
  exact cell_lt a (lt_of_lt_of_le (List.mem_range.mp (List.mem_reverse.mp hj)) ht)

end Lumii.Driver.Addressed.Primitive.Flat.Exchange
