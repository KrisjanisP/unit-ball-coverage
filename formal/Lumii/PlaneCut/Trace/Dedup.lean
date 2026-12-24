import Mathlib

/-! Compare masks as filtered sublists of a common input, including repetitions. -/

namespace Lumii.PlaneCut.Trace

variable {K : Type} [DecidableEq K]

/-- Compare two rows, charging one key equality for each visited pair of heads. -/
def countedMaskEq : List K → List K → Bool × ℕ
  | [], [] => (true, 0)
  | [], _ :: _ => (false, 0)
  | _ :: _, [] => (false, 0)
  | a :: x, b :: y =>
    if a = b then
      let r := countedMaskEq x y
      (r.1, r.2 + 1)
    else (false, 1)

/-- Search for a row from left to right, charging one per visited row in
addition to the key comparisons. -/
def countedMaskMem (x : List K) : List (List K) → Bool × ℕ
  | [] => (false, 0)
  | y :: Y =>
    let c := countedMaskEq x y
    if c.1 then (true, c.2 + 1)
    else
      let r := countedMaskMem x Y
      (r.1, c.2 + 1 + r.2)

/-- Right-fold deduplication: retain a row only if it is absent from the
already deduplicated suffix. The counter pays for row visits and key comparisons. -/
def unique : List (List K) → List (List K) × ℕ
  | [] => ([], 0)
  | x :: X =>
    let r := unique X
    let c := countedMaskMem x r.1
    (if c.1 then r.1 else x :: r.1, r.2 + c.2)

theorem countedMaskEq_true (x y : List K) :
    (countedMaskEq x y).1 = true ↔ x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [countedMaskEq]
  | cons a x ih =>
    cases y with
    | nil => simp [countedMaskEq]
    | cons b y => by_cases h : a = b <;> simp [countedMaskEq, h, ih]

private theorem countedMaskEq_le (x y : List K) :
    (countedMaskEq x y).2 ≤ x.length := by
  induction x generalizing y with
  | nil => cases y <;> simp [countedMaskEq]
  | cons a x ih =>
    cases y with
    | nil => simp [countedMaskEq]
    | cons b y =>
      by_cases h : a = b
      · simpa [countedMaskEq, h] using Nat.add_le_add_right (ih y) 1
      · simp [countedMaskEq, h]

theorem countedMaskMem_true (x : List K) (Y : List (List K)) :
    (countedMaskMem x Y).1 = true ↔ x ∈ Y := by
  induction Y with
  | nil => simp [countedMaskMem]
  | cons y Y ih =>
    simp only [countedMaskMem, List.mem_cons]
    split
    · rename_i h
      simp [(countedMaskEq_true x y).mp h]
    · rename_i h
      simp [ih, mt (countedMaskEq_true x y).mpr h]

private theorem countedMaskMem_le (x : List K) (Y : List (List K)) :
    (countedMaskMem x Y).2 ≤ (1 + x.length) * Y.length := by
  induction Y with
  | nil => simp [countedMaskMem]
  | cons y Y ih =>
    have hc : (countedMaskEq x y).2 + 1 ≤ 1 + x.length := by
      simpa only [Nat.add_comm] using Nat.add_le_add_right (countedMaskEq_le x y) 1
    simp only [countedMaskMem, List.length_cons, Nat.mul_succ]
    split
    · exact hc.trans (Nat.le_add_left _ _)
    · simpa only [Nat.add_comm] using Nat.add_le_add hc ih

theorem unique_eq_dedup (X : List (List K)) : (unique X).1 = X.dedup := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    simp only [unique, countedMaskMem_true, ih, List.dedup_cons']
    by_cases h : x ∈ X.dedup <;> simp [h]

theorem unique_cost_le (n : ℕ) (X : List (List K))
    (bounded : ∀ x ∈ X, x.length ≤ n) :
    (unique X).2 ≤ (1 + n) * X.length ^ 2 := by
  induction X with
  | nil => simp [unique]
  | cons x X ih =>
    have hr := ih fun y hy => bounded y (List.mem_cons_of_mem _ hy)
    have hc : (countedMaskMem x (unique X).1).2 ≤ (1 + n) * X.length :=
      (countedMaskMem_le x _).trans (Nat.mul_le_mul
        (Nat.add_le_add_left (bounded x List.mem_cons_self) 1)
        (by rw [unique_eq_dedup]; exact (List.dedup_sublist X).length_le))
    simp only [unique, List.length_cons]
    calc
      _ ≤ (1 + n) * X.length ^ 2 + (1 + n) * X.length := Nat.add_le_add hr hc
      _ = (1 + n) * (X.length ^ 2 + X.length) := by rw [Nat.mul_add]
      _ ≤ (1 + n) * (X.length + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)

/-- On filters of one fixed list, support determines the whole row, even
when the input has repeated keys. -/
theorem filter_eq_of_support_eq (L : List K) {p q : K → Bool}
    (h : (↑(L.filter p).toFinset : Set K) = ↑(L.filter q).toFinset) :
    L.filter p = L.filter q := by
  apply List.filter_congr
  intro k hk
  have hm : k ∈ L.filter p ↔ k ∈ L.filter q := by
    simpa only [Finset.mem_coe, List.mem_toFinset] using Set.ext_iff.mp h k
  exact Bool.eq_iff_iff.mpr (by simpa only [List.mem_filter, hk, true_and] using hm)

/-- Deduplicate normalized mask rows, bounding the charged comparisons and
ensuring the distinct rows also have distinct supports. -/
theorem unique_spec (L : List K) (X : List (List K))
    (normalized : ∀ x ∈ X, ∃ p : K → Bool, x = L.filter p) :
    (unique X).1 = X.dedup ∧
    (unique X).2 ≤ (1 + L.length) * (1 + X.length) ^ 2 ∧
    ((unique X).1.map (fun x => (↑x.toFinset : Set K))).Nodup := by
  refine ⟨unique_eq_dedup X, ?_, ?_⟩
  · have hb : ∀ x ∈ X, x.length ≤ L.length := by
      intro x hx
      obtain ⟨p, rfl⟩ := normalized x hx
      exact List.length_filter_le p L
    exact (unique_cost_le L.length X hb).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  · rw [unique_eq_dedup]
    apply (List.nodup_dedup X).map_on
    intro x hx y hy h
    obtain ⟨p, rfl⟩ := normalized x (List.mem_dedup.mp hx)
    obtain ⟨q, rfl⟩ := normalized y (List.mem_dedup.mp hy)
    exact filter_eq_of_support_eq L h

end Lumii.PlaneCut.Trace
