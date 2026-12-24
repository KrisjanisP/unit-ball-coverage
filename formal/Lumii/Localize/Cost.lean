import Lumii.Localize.Search
import Lumii.Localize.Windows

/-!
Use a quasilinear allowance for sorting at every node. The children's
sorts cost at most four times the parent's allowance together. The
terminal calls are charged exactly once, in the sum over leaf positions.
-/

open Lumii.ScoreBound
namespace Lumii.Localize

variable {I : Type} {D : ℕ}

theorem sorting_linear (n : ℕ) : n+1 ≤ sorting n :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem work_linear (p : I → Point D) (J : List (Fin D)) (L : List I) :
    L.length+1 ≤ work p J L :=
  (sorting_linear L.length).trans (Nat.le_add_right _ _)

theorem sorts_sum (v : I → ℝ) (L : List I) :
    ((strips v L).map (fun X => sorting X.length)).sum ≤ 4 * sorting L.length := by
  let k := Nat.clog 2 L.length + 1
  calc
    _ ≤ ((strips v L).map (fun X => 2 * X.length * k)).sum := by
      apply List.sum_le_sum
      intro X hX
      have h := List.length_pos_iff.mpr (strips_mem v L hX).1
      exact Nat.mul_le_mul (by omega) (Nat.succ_le_succ (Nat.clog_mono_right 2
        (strips_length_le v L hX)))
    _ = 2 * ((strips v L).map List.length).sum * k := by
      rw [List.sum_map_mul_right, List.sum_map_mul_left]
    _ ≤ 2 * (2 * (L.length+1)) * k := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        ((strips_length_sum v L).trans (Nat.mul_le_mul_left 2 (Nat.le_succ _))))
    _ = 4 * sorting L.length := by unfold sorting k; ring

private theorem bill_flatMap (U : List (List I)) (f : List I → List (List I)) :
    (U.map (fun X => bill D (f X))).sum = bill D (U.flatMap f) := by
  induction U with
  | nil => simp [bill]
  | cons X U ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons]
    simp only [bill, List.map_append, List.sum_append]

theorem step_work (p : I → Point D) (j : Fin D) (J : List (Fin D)) (L : List I) :
    sorting L.length + ((strips (fun i => p i j) L).map (work p J)).sum ≤
      5 * work p (j::J) L := by
  have h := sorts_sum (fun i => p i j) L
  unfold work
  rw [List.sum_map_add, bill_flatMap, leaves]
  omega

end Lumii.Localize
