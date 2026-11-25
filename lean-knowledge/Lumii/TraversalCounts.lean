import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Count

/-!
# Visit counts in linear traversal words

Each concave visit is a barrier. The convex gap before each barrier, and the
final convex gap, have nonnegative lengths. Counts are of visits, not supports.
-/

namespace Lumii.TraversalCounts

inductive Barrier
  | L | R | F
  deriving DecidableEq

inductive Letter
  | convex
  | concave (kind : Barrier)

/-- Each pair records the convex gap immediately preceding that barrier. -/
structure Word where
  blocks : List (ℕ × Barrier)
  finalRun : ℕ

def Word.decode (w : Word) : List Letter :=
  (w.blocks.flatMap fun (n, k) => List.replicate n .convex ++ [.concave k]) ++
    List.replicate w.finalRun .convex

theorem decode_surjective : Function.Surjective Word.decode := by
  intro letters
  induction letters with
  | nil => exact ⟨⟨[], 0⟩, rfl⟩
  | cons a _ ih =>
    obtain ⟨⟨blocks, finalRun⟩, rfl⟩ := ih
    cases a with
    | concave k => exact ⟨⟨(0, k) :: blocks, finalRun⟩, rfl⟩
    | convex =>
      cases blocks with
      | nil => exact ⟨⟨[], finalRun + 1⟩, rfl⟩
      | cons block blocks =>
        obtain ⟨n, k⟩ := block
        exact ⟨⟨(n + 1, k) :: blocks, finalRun⟩, rfl⟩

def Word.convexRuns (w : Word) : List ℕ :=
  w.blocks.map Prod.fst ++ [w.finalRun]

def Word.barriers (w : Word) : List Barrier :=
  w.blocks.map Prod.snd

def Word.rawLength (w : Word) : ℕ :=
  w.convexRuns.sum + w.barriers.length

theorem Word.length_decode (w : Word) : w.decode.length = w.rawLength := by
  obtain ⟨blocks, finalRun⟩ := w
  induction blocks with
  | nil => simp [Word.decode, Word.rawLength, Word.convexRuns, Word.barriers]
  | cons block blocks ih =>
    obtain ⟨n, k⟩ := block
    simp [Word.decode, Word.rawLength, Word.convexRuns, Word.barriers] at ih ⊢
    omega

/-- The interior visits of each convex run, deleting its first and last
positions (a singleton loses only one and an empty gap loses none). -/
def Word.essentialConvex (w : Word) : ℕ :=
  (w.convexRuns.map (· - 2)).sum

def Word.essentialL (w : Word) : ℕ := w.barriers.count .L - 2

def Word.essentialR (w : Word) : ℕ := w.barriers.count .R - 2

def Word.allF (w : Word) : ℕ := w.barriers.count .F

/-- Count visits of `kind` with both a preceding and a following visit of that
kind. `seen` records whether the already processed prefix contains `kind`. -/
def witnessedCount (kind : Barrier) (seen : Bool) : List Barrier → ℕ
  | [] => 0
  | k :: ks =>
    if k = kind then
      (if seen = true ∧ kind ∈ ks then 1 else 0) + witnessedCount kind true ks
    else witnessedCount kind seen ks

theorem witnessedCount_eq (kind : Barrier) (seen : Bool) (ks : List Barrier) :
    witnessedCount kind seen ks = ks.count kind - (if seen then 1 else 2) := by
  induction ks generalizing seen with
  | nil => cases seen <;> simp [witnessedCount]
  | cons k ks ih =>
    by_cases h : k = kind
    · subst k
      by_cases hm : kind ∈ ks
      · cases seen <;> simp [witnessedCount, ih, hm]
      · have hz := List.count_eq_zero.mpr hm
        cases seen <;> simp [witnessedCount, ih, hm, hz]
    · simp [witnessedCount, ih, h]

theorem Word.essentialL_eq_witnessedCount (w : Word) :
    w.essentialL = witnessedCount .L false w.barriers :=
  (witnessedCount_eq .L false w.barriers).symm

theorem Word.essentialR_eq_witnessedCount (w : Word) :
    w.essentialR = witnessedCount .R false w.barriers :=
  (witnessedCount_eq .R false w.barriers).symm

private theorem sum_le_trimmed_add (runs : List ℕ) :
    runs.sum ≤ (runs.map (· - 2)).sum + 2 * runs.length := by
  induction runs with
  | nil => simp
  | cons n runs ih =>
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    omega

private theorem barrier_length_eq (ks : List Barrier) :
    ks.length = ks.count .L + ks.count .R + ks.count .F := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    cases k <;> simp <;> omega

theorem Word.concave_le_essential_add (w : Word) :
    w.barriers.length ≤ w.essentialL + w.essentialR + w.allF + 4 := by
  rw [barrier_length_eq w.barriers]
  unfold Word.essentialL Word.essentialR Word.allF
  omega

theorem Word.rawLength_le_convex_add_concave (w : Word) :
    w.rawLength ≤ w.essentialConvex + 3 * w.barriers.length + 2 := by
  have hr : w.convexRuns.length = w.barriers.length + 1 := by
    simp [Word.convexRuns, Word.barriers]
  have h := sum_le_trimmed_add w.convexRuns
  rw [hr] at h
  unfold Word.rawLength Word.essentialConvex
  omega

theorem Word.rawLength_le_essential_add (w : Word) :
    w.rawLength ≤ w.essentialConvex + 3 * (w.essentialL + w.essentialR + w.allF) + 14 := by
  have h₁ := w.rawLength_le_convex_add_concave
  have h₂ := w.concave_le_essential_add
  omega

theorem sum_rawLength_le_essential_add (words : List Word) :
    (words.map Word.rawLength).sum ≤ (words.map Word.essentialConvex).sum +
      3 * ((words.map Word.essentialL).sum + (words.map Word.essentialR).sum +
        (words.map Word.allF).sum) + 14 * words.length := by
  induction words with
  | nil => simp
  | cons w words ih =>
    have hw := w.rawLength_le_essential_add
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

end Lumii.TraversalCounts
