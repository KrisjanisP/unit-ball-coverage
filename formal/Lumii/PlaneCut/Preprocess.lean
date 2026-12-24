import Lumii.PlaneCut.Input
import Lumii.PlaneCut.Stopped

/-! Feed one grouped row list to the stopped solver, and account for grouping separately. -/

namespace Lumii.PlaneCut.Input
noncomputable section
open scoped Classical

/-- Group once and use the unique rows to specify the solver's key set
and weight functions extensionally. This does not assign a cost to `lookup`. -/
def stoppedRows {α : Type*} (A : Finset α) (f : α → Key) (w v : α → ℝ) : Answer :=
  let G := (group (rows A f w v)).1
  Stopped.solve (G.map Row.key).toFinset (lookup Row.inside G) (lookup Row.outside G)

theorem stoppedRows_eq_indexed {α : Type*} (A : Finset α) (f : α → Key) (w v : α → ℝ) :
    stoppedRows A f w v = Stopped.indexed A f w v := by
  have hi : lookup Row.inside (group (rows A f w v)).1 = groupedWeight A f w :=
    funext fun k => (group_rows_lookup A f w v k).1
  have ho : lookup Row.outside (group (rows A f w v)).1 = groupedWeight A f v :=
    funext fun k => (group_rows_lookup A f w v k).2
  unfold stoppedRows Stopped.indexed
  dsimp only
  rw [group_rows_keys, hi, ho]

theorem stoppedRows_spec {α : Type*} (A : Finset α) (f : α → Key) (w v : α → ℝ)
    (hp : ∀ a ∈ A, 0 < (f a).2) (hn : ∀ a ∈ A, 0 ≤ w a ∧ 0 ≤ v a) :
    let r := stoppedRows A f w v
    r.2 = inputScore A f w v r.1 ∧ ∀ x, inputScore A f w v x ≤ r.2 := by
  simpa only [stoppedRows_eq_indexed] using Stopped.indexed_spec A f w v hp hn

/-- Slot reserve for `insert`, allowing both the old list and its result,
and two slots for current insertion state. On an unequal head, reserve
one old head slot, one eventual result head slot, and one return-frame
slot across the recursive call. Rows and frames are counted as slots,
not scalar words. -/
def insertReserve (r : Row) : List Row → ℕ
  | [] => 3
  | s :: L =>
    let live := (s :: L).length + (insert r (s :: L)).1.length + 2
    if r.key = s.key then live else max live (3 + insertReserve r L)

theorem insertReserve_le (r : Row) (L : List Row) :
    insertReserve r L ≤ 3 * L.length + 3 := by
  induction L with
  | nil => simp [insertReserve]
  | cons s L ih =>
    have hlen := insert_length_le r (s :: L)
    rw [insertReserve]
    dsimp only [List.length_cons] at hlen ⊢
    split
    · omega
    · exact max_le (by omega) (by omega)

/-- Slot reserve for the right fold `group`. While grouping the tail,
retain only the current head and one return-frame slot in addition to
the tail's reserve. At insertion, retain the input list once and one
fold-state slot, in addition to the insertion reserve on the grouped tail.
The reserve does not include materializing the input rows from a `Finset`,
forming the key set, or using the weights in the solver. -/
def groupReserve : List Row → ℕ
  | [] => 1
  | r :: L =>
    max (2 + groupReserve L) ((r :: L).length + 1 + insertReserve r (group L).1)

theorem groupReserve_le (L : List Row) :
    groupReserve L ≤ 4 * L.length + 1 := by
  induction L with
  | nil => simp [groupReserve]
  | cons r L ih =>
    have hi := insertReserve_le r (group L).1
    have hl := group_length_le L
    rw [groupReserve]
    simp only [List.length_cons]
    exact max_le (by omega) (by omega)

end
end Lumii.PlaneCut.Input
