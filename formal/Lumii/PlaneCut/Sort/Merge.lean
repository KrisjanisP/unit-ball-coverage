import Mathlib

/-! Comparison counters for the list merge and merge-sort recurrences. -/

namespace Lumii.PlaneCut.Sort

variable {α : Type*}

/-- Merge as in `List.merge`, counting one comparison when both inputs are nonempty. -/
def merge (le : α → α → Bool) : List α → List α → List α × ℕ
  | [], ys => (ys, 0)
  | xs, [] => (xs, 0)
  | x :: xs, y :: ys =>
    if le x y then
      let r := merge le xs (y :: ys)
      (x :: r.1, r.2 + 1)
    else
      let r := merge le (x :: xs) ys
      (y :: r.1, r.2 + 1)
termination_by xs ys => xs.length + ys.length

theorem merge_spec (le : α → α → Bool) (xs ys : List α) :
    (merge le xs ys).1 = xs.merge ys le ∧ (merge le xs ys).2 ≤ xs.length + ys.length := by
  induction xs, ys using List.merge.induct le with
  | case1 ys => simp [merge]
  | case2 xs _ => cases xs <;> simp [merge]
  | case3 x xs y ys h ih =>
    simp only [merge.eq_3, List.merge.eq_3, ite_eq_left h, ih.1, true_and, List.length_cons]
    have := ih.2
    simp only [List.length_cons] at this
    omega
  | case4 x xs y ys h ih =>
    simp only [merge.eq_3, List.merge.eq_3, ite_eq_right h, ih.1, true_and, List.length_cons]
    have := ih.2
    simp only [List.length_cons] at this
    omega

open List.MergeSort.Internal (splitInTwo)

/-- Follow the `List.mergeSort` recurrence, counting only comparator calls. -/
def run (le : α → α → Bool) : List α → List α × ℕ
  | [] => ([], 0)
  | [a] => ([a], 0)
  | a :: b :: xs =>
    let halves := splitInTwo ⟨a :: b :: xs, rfl⟩
    let l := run le halves.1
    let r := run le halves.2
    let m := merge le l.1 r.1
    (m.1, l.2 + r.2 + m.2)
termination_by xs => xs.length
decreasing_by
  · change halves.1.1.length < (a :: b :: xs).length
    rw [halves.1.2]
    simp only [List.length_cons]
    omega
  · change halves.2.1.length < (a :: b :: xs).length
    rw [halves.2.2]
    simp only [List.length_cons]
    omega

theorem run_spec (le : α → α → Bool) (xs : List α) :
    (run le xs).1 = xs.mergeSort le ∧ (run le xs).2 ≤ xs.length * Nat.clog 2 xs.length := by
  induction xs, le using List.mergeSort.induct with
  | case1 le => simp [run]
  | case2 le a => simp [run]
  | case3 a b xs le halves _ _ ihl ihr =>
    let n := (a :: b :: xs).length
    let k := Nat.clog 2 n - 1
    let l := run le halves.1
    let r := run le halves.2
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by
      dsimp [n]
      omega)
    have hk : k.succ = Nat.clog 2 n := by dsimp [k]; omega
    have hn : n ≤ 2 ^ k * 2 := by
      rw [← Nat.pow_succ, hk]
      exact Nat.le_pow_clog (by decide) n
    have hll : halves.1.1.length = (n + 1) / 2 := halves.1.2
    have hrl : halves.2.1.length = n / 2 := halves.2.2
    have hsum : halves.1.1.length + halves.2.1.length = n := by omega
    have hlk : Nat.clog 2 halves.1.1.length ≤ k :=
      Nat.clog_le_of_le_pow (by omega)
    have hrk : Nat.clog 2 halves.2.1.length ≤ k :=
      Nat.clog_le_of_le_pow (by omega)
    have hlcost : l.2 ≤ halves.1.1.length * k :=
      ihl.2.trans (Nat.mul_le_mul_left _ hlk)
    have hrcost : r.2 ≤ halves.2.1.length * k :=
      ihr.2.trans (Nat.mul_le_mul_left _ hrk)
    have hm := merge_spec le l.1 r.1
    have hmcost : (merge le l.1 r.1).2 ≤ n := by
      calc
        _ ≤ l.1.length + r.1.length := hm.2
        _ = n := by
          change (run le halves.1).1.length + (run le halves.2).1.length = n
          rw [ihl.1, ihr.1, List.length_mergeSort, List.length_mergeSort, hsum]
    constructor
    · rw [run.eq_3, List.mergeSort.eq_3]
      change (merge le l.1 r.1).1 = _
      rw [hm.1]
      change ((run le halves.1).1).merge (run le halves.2).1 le = _
      rw [ihl.1, ihr.1]
    · rw [run.eq_3]
      change l.2 + r.2 + (merge le l.1 r.1).2 ≤ n * Nat.clog 2 n
      calc
        _ ≤ halves.1.1.length * k + halves.2.1.length * k + n :=
          Nat.add_le_add (Nat.add_le_add hlcost hrcost) hmcost
        _ = n * Nat.clog 2 n := by rw [← Nat.add_mul, hsum, ← Nat.mul_succ, hk]

end Lumii.PlaneCut.Sort
