import Lumii.PlaneCut.Grouped

/-! Group input rows by exact key equality, counting just the key tests. -/

namespace Lumii.PlaneCut.Input
noncomputable section
open scoped Classical

structure Row where
  key : Key
  inside : ℝ
  outside : ℝ

/-- Keep the existing key and add both incoming weights. -/
def Row.accumulate (s r : Row) : Row :=
  ⟨s.key, r.inside + s.inside, r.outside + s.outside⟩

/-- Scan once, replacing the first equal row or appending if there is none. -/
def insert (r : Row) : List Row → List Row × ℕ
  | [] => ([r], 0)
  | s :: L =>
    if r.key = s.key then (s.accumulate r :: L, 1)
    else
      let out := insert r L
      (s :: out.1, out.2 + 1)

/-- Group the tail first and charge each insert to the running test count. -/
def group (L : List Row) : List Row × ℕ :=
  L.foldr (fun r acc =>
    let out := insert r acc.1
    (out.1, acc.2 + out.2)) ([], 0)

theorem group_nil : group [] = ([], 0) := rfl

theorem group_cons (r : Row) (L : List Row) :
    group (r :: L) = ((insert r (group L).1).1, (group L).2 + (insert r (group L).1).2) :=
  rfl

/-- The length of the initial unequal prefix, plus the first equal test if present. -/
theorem insert_tests_eq (r : Row) (L : List Row) :
    (insert r L).2 = min L.length ((L.takeWhile (fun s => decide (r.key ≠ s.key))).length + 1) := by
  induction L with
  | nil => simp [insert]
  | cons s L ih =>
    by_cases h : r.key = s.key
    · simp [insert, h]
    · simp [insert, h, ih, Nat.succ_min_succ]

theorem group_tests_cons (r : Row) (L : List Row) :
    (group (r :: L)).2 =
      (group L).2 + min (group L).1.length
        (((group L).1.takeWhile (fun s => decide (r.key ≠ s.key))).length + 1) := by
  rw [group_cons]
  exact congrArg ((group L).2 + ·) (insert_tests_eq r (group L).1)

theorem insert_tests_le (r : Row) (L : List Row) : (insert r L).2 ≤ L.length := by
  rw [insert_tests_eq]
  exact min_le_left _ _

theorem mem_insert_keys (r : Row) (L : List Row) (k : Key) :
    k ∈ (insert r L).1.map Row.key ↔ k = r.key ∨ k ∈ L.map Row.key := by
  induction L with
  | nil => simp [insert]
  | cons s L ih =>
    by_cases h : r.key = s.key
    · simp [insert, Row.accumulate, h]
    · simp [insert, h, ih, or_left_comm]

theorem insert_keys_nodup (r : Row) (L : List Row) (hL : (L.map Row.key).Nodup) :
    ((insert r L).1.map Row.key).Nodup := by
  induction L with
  | nil => simp [insert]
  | cons s L ih =>
    obtain ⟨hs, hL⟩ := List.nodup_cons.mp hL
    by_cases h : r.key = s.key
    · simpa [insert, Row.accumulate, h, List.nodup_cons] using And.intro hs hL
    · simp [insert, h, List.nodup_cons, mem_insert_keys, Ne.symm h, hs, ih hL]

theorem insert_length_le (r : Row) (L : List Row) : (insert r L).1.length ≤ L.length + 1 := by
  induction L with
  | nil => simp [insert]
  | cons s L ih =>
    by_cases h : r.key = s.key
    · simp [insert, h]
    · simpa [insert, h] using Nat.succ_le_succ ih

theorem group_keys_nodup (L : List Row) : ((group L).1.map Row.key).Nodup := by
  induction L with
  | nil => simp [group]
  | cons r L ih => exact insert_keys_nodup r (group L).1 ih

theorem mem_group_keys (L : List Row) (k : Key) :
    k ∈ (group L).1.map Row.key ↔ k ∈ L.map Row.key := by
  induction L with
  | nil => rfl
  | cons r L ih => simp [group_cons, mem_insert_keys, ih]

theorem group_keys (L : List Row) :
    ((group L).1.map Row.key).toFinset = (L.map Row.key).toFinset := by
  ext k
  simpa only [List.mem_toFinset] using mem_group_keys L k

theorem group_length_le (L : List Row) : (group L).1.length ≤ L.length := by
  induction L with
  | nil => simp [group]
  | cons r L ih =>
    exact (insert_length_le r (group L).1).trans (Nat.succ_le_succ ih)

theorem group_tests_le (L : List Row) : (group L).2 ≤ L.length ^ 2 := by
  induction L with
  | nil => simp [group]
  | cons r L ih =>
    rw [group_cons]
    calc
      (group L).2 + (insert r (group L).1).2 ≤ L.length ^ 2 + L.length :=
        Nat.add_le_add ih ((insert_tests_le r (group L).1).trans (group_length_le L))
      _ ≤ (r :: L).length ^ 2 := by
        simp only [List.length_cons]
        nlinarith

/-- Sum a weight on the rows with key `k` (including all duplicates). -/
def coefficient (weight : Row → ℝ) (L : List Row) (k : Key) : ℝ :=
  (L.map (fun r => if r.key = k then weight r else 0)).sum

private theorem coefficient_cons (weight : Row → ℝ) (r : Row) (L : List Row) (k : Key) :
    coefficient weight (r :: L) k =
      (if r.key = k then weight r else 0) + coefficient weight L k :=
  rfl

theorem insert_coefficient (weight : Row → ℝ)
    (hw : ∀ s r, weight (s.accumulate r) = weight r + weight s)
    (r : Row) (L : List Row) (k : Key) :
    coefficient weight (insert r L).1 k = coefficient weight (r :: L) k := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    by_cases h : r.key = s.key
    · by_cases hk : s.key = k <;>
        simp [insert, h, hk, coefficient_cons, show (s.accumulate r).key = s.key from rfl,
          hw, add_assoc]
    · simp [insert, h, coefficient_cons, ih, add_left_comm]

theorem group_coefficient (weight : Row → ℝ)
    (hw : ∀ s r, weight (s.accumulate r) = weight r + weight s) (L : List Row) (k : Key) :
    coefficient weight (group L).1 k = coefficient weight L k := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [group_cons, insert_coefficient weight hw, coefficient_cons,
      coefficient_cons, ih]

theorem group_weights (L : List Row) (k : Key) :
    coefficient Row.inside (group L).1 k = coefficient Row.inside L k ∧
      coefficient Row.outside (group L).1 k = coefficient Row.outside L k :=
  ⟨group_coefficient Row.inside (fun _ _ => rfl) L k,
    group_coefficient Row.outside (fun _ _ => rfl) L k⟩

/-- Read the first row with key `k`, or use zero if the key is absent. -/
def lookup (weight : Row → ℝ) (L : List Row) (k : Key) : ℝ :=
  ((L.find? (fun r => decide (r.key = k))).map weight).getD 0

private theorem coefficient_eq_zero_of_not_mem (weight : Row → ℝ) (L : List Row) (k : Key)
    (h : k ∉ L.map Row.key) : coefficient weight L k = 0 := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [coefficient_cons, Ne.symm h.1, ih h.2]

theorem lookup_eq_coefficient (weight : Row → ℝ) (L : List Row) (k : Key)
    (hL : (L.map Row.key).Nodup) : lookup weight L k = coefficient weight L k := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    obtain ⟨hr, hL⟩ := List.nodup_cons.mp hL
    by_cases h : r.key = k
    · subst k
      simp [lookup, coefficient_cons, coefficient_eq_zero_of_not_mem weight L r.key hr]
    · simpa [lookup, coefficient_cons, h] using ih hL

def rows {α : Type*} (A : Finset α) (f : α → Key) (w v : α → ℝ) : List Row :=
  A.toList.map (fun a => ⟨f a, w a, v a⟩)

theorem coefficient_rows {α : Type*} (A : Finset α) (f : α → Key) (w v : α → ℝ)
    (weight : Row → ℝ) (k : Key) :
    coefficient weight (rows A f w v) k =
      groupedWeight A f (fun a => weight ⟨f a, w a, v a⟩) k := by
  simp only [coefficient, rows, List.map_map, Function.comp_apply, Finset.sum_map_toList,
    groupedWeight, Finset.sum_filter]

theorem group_rows_lookup {α : Type*} (A : Finset α) (f : α → Key) (w v : α → ℝ) (k : Key) :
    lookup Row.inside (group (rows A f w v)).1 k = groupedWeight A f w k ∧
      lookup Row.outside (group (rows A f w v)).1 k = groupedWeight A f v k := by
  have hn := group_keys_nodup (rows A f w v)
  have hw := group_weights (rows A f w v) k
  exact ⟨(lookup_eq_coefficient _ _ _ hn).trans (hw.1.trans (coefficient_rows A f w v _ k)),
    (lookup_eq_coefficient _ _ _ hn).trans (hw.2.trans (coefficient_rows A f w v _ k))⟩

theorem group_rows_keys {α : Type*} (A : Finset α) (f : α → Key) (w v : α → ℝ) :
    ((group (rows A f w v)).1.map Row.key).toFinset = A.image f := by
  rw [group_keys]
  ext k
  simp [rows, List.mem_map, Finset.mem_image]

end
end Lumii.PlaneCut.Input
