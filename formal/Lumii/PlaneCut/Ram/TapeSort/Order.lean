import Lumii.PlaneCut.Ram.TapeSort.Code
import Lumii.PlaneCut.Weighted.Stage

/-! Six-word encodings and comparison expressions for the two tape sorts. -/

namespace Lumii.PlaneCut.Ram.TapeSort
noncomputable section
open Input

def key6 (k : Key) : Fin 6 → ℝ := ![k.1 0,k.1 1,k.2,0,0,0]

def event6 (q : ℝ × Row) : Fin 6 → ℝ :=
  ![q.1,q.2.key.1 0,q.2.key.1 1,q.2.key.2,q.2.inside,q.2.outside]

def keyLE (k l : Key) := decide (Listing.keyTuple k ≤ Listing.keyTuple l)

def keyCmp : E :=
  .either (.strict (.load 0) (.load 6))
    (.both (.both (.weak (.load 0) (.load 6)) (.weak (.load 6) (.load 0)))
      (.either (.strict (.load 1) (.load 7))
        (.both (.both (.weak (.load 1) (.load 7)) (.weak (.load 7) (.load 1)))
          (.weak (.load 2) (.load 8)))))

def eventCmp : E := .weak (.load 0) (.load 6)

theorem key_computes : Computes keyCmp key6 keyLE := by
  intro k l
  simp only [keyCmp, Expr.yes_either, Expr.yes_both, Expr.yes_strict, Expr.yes_weak,
    Expr.val, keyLE, decide_eq_true_eq]
  change (k.1 0 < l.1 0 ∨ (k.1 0 ≤ l.1 0 ∧ l.1 0 ≤ k.1 0) ∧
    (k.1 1 < l.1 1 ∨ (k.1 1 ≤ l.1 1 ∧ l.1 1 ≤ k.1 1) ∧ k.2 ≤ l.2)) ↔
      Listing.keyTuple k ≤ Listing.keyTuple l
  simp only [Listing.keyTuple, Prod.Lex.toLex_le_toLex, le_antisymm_iff]

theorem event_computes : Computes eventCmp event6 Sweep.timeLE := by
  intro x y
  simp only [eventCmp, Expr.yes_weak, Expr.val, Sweep.timeLE, decide_eq_true_eq]
  rfl

theorem keys_eq (D : Block) :
    (D.data.map Row.key).mergeSort keyLE = Listing.enumerate D.keys := by
  have h {α : Type} [LinearOrder α] (L : List α) (hn : L.Nodup) :
      L.mergeSort (fun a b => decide (a ≤ b)) = (Listing.ofOrder α).enumerate ⟨L,hn⟩ :=
    (Multiset.coe_sort L (· ≤ ·)).symm
  exact @h Key (LinearOrder.lift' Listing.keyTuple Listing.keyTuple_injective)
    (D.data.map Row.key) D.distinct

end
end Lumii.PlaneCut.Ram.TapeSort
