import Lumii.Localize.QuotaTable

/-!
Tabulate all quota answers by extending the table from the highest quota down.
-/

namespace Lumii.Localize.Profile

noncomputable section

variable {X : Type}

def scan (cost : X → ℝ) (t : ℕ → Option (X × ℕ)) (q n : ℕ) :
    List (Option (X × ℕ)) :=
  match n with
  | 0 => []
  | n + 1 =>
    let rest := scan cost t (q + 1) n
    choose cost (t q) (rest.headD none) :: rest

def answers (cost : X → ℝ) (L : List (X × ℕ)) (N : ℕ) : List (Option (X × ℕ)) :=
  scan cost (collect cost L) 0 (N + 1)

theorem scan_length (cost : X → ℝ) (t : ℕ → Option (X × ℕ)) (q n : ℕ) :
    (scan cost t q n).length = n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp only [scan, List.length_cons, ih]

theorem scan_getD_eq_suffix (cost : X → ℝ) (t : ℕ → Option (X × ℕ)) (b n i : ℕ) :
    (scan cost t b n)[i]?.getD none = suffix cost t (b + i) (n - i) := by
  induction n generalizing b i with
  | zero => simp [scan, suffix]
  | succ n ih =>
    cases i with
    | zero =>
      rw [scan, List.getElem?_cons_zero, Option.getD_some, List.headD_eq_head?_getD,
        List.head?_eq_getElem?, ih]
      simp only [Nat.add_zero, Nat.sub_zero, suffix]
    | succ i =>
      rw [scan, List.getElem?_cons_succ, ih, Nat.succ_sub_succ_eq_sub]
      rw [show b + (i + 1) = b + 1 + i by omega]

theorem scan_eq_scanr_dropLast (cost : X → ℝ) (t : ℕ → Option (X × ℕ)) (q n : ℕ) :
    scan cost t q n =
      ((List.range' q n).scanr (fun i acc => choose cost (t i) acc) none).dropLast := by
  have hs (b n : ℕ) :
      scan cost t b n ++ [none] =
        (List.range' b n).scanr (fun i acc => choose cost (t i) acc) none := by
    induction n generalizing b with
    | zero => simp [scan]
    | succ n ih =>
      have hh (rest : List (Option (X × ℕ))) :
          rest.headD none = (rest ++ [none]).headD none := by
        cases rest <;> rfl
      rw [scan, List.cons_append, List.range'_succ, List.scanr_cons, hh, ih]
      simp only [List.headD_eq_head?_getD, List.head?_scanr, Option.getD_some, List.foldr_cons]
  simpa only [List.dropLast_concat] using congrArg List.dropLast (hs q n)

theorem answers_length (cost : X → ℝ) (L : List (X × ℕ)) (N : ℕ) :
    (answers cost L N).length = N + 1 :=
  scan_length cost (collect cost L) 0 (N + 1)

theorem answers_getD_eq_lookup (cost : X → ℝ) (L : List (X × ℕ)) (N q : ℕ) :
    (answers cost L N)[q]?.getD none = lookup cost L N q := by
  simpa only [answers, lookup, Nat.zero_add] using
    scan_getD_eq_suffix cost (collect cost L) 0 (N + 1) q

theorem answers_spec {level : X → ℕ} {cost : X → ℝ} {L : List (X × ℕ)} {N : ℕ}
    (hd : Dominates level cost L) (hb : ∀ x, level x ≤ N) (q : ℕ) :
    match (answers cost L N)[q]?.getD none with
    | none => ∀ x, level x < q
    | some u => u ∈ L ∧ u.2 = level u.1 ∧ q ≤ u.2 ∧
        ∀ x, q ≤ level x → cost u.1 ≤ cost x ∧ (cost x = cost u.1 → level x ≤ u.2) := by
  rw [answers_getD_eq_lookup]
  exact lookup_spec hd hb q

end

end Lumii.Localize.Profile
