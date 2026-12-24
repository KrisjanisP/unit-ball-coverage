import Lumii.PlaneCut.Ram.Unroll.Batch
import Lumii.PlaneCut.Ram.Unroll.Branch
import Lumii.PlaneCut.Ram.Unroll.Words
import Lumii.PlaneCut.Wall.Emit

/-!
Enumerate the active entries of a batch in the prescribed order. Equality
and order tests compare decoded values, not the syntax of the entries.
-/

namespace Lumii.PlaneCut.Ram.Unroll
open Wall

variable {n : ℕ} {α β : Type} {v : Fin n → ℝ} {d : α → β}

namespace Branch

/-- Keep the last representative of each value, as in `List.dedup`. -/
def dedup (eq : α → α → Expr n) (L : List α) : Branch n (List α) :=
  match L with
  | [] => .ret []
  | a :: L =>
    let tail := dedup eq L
    .test (Expr.any L fun b => eq b a) tail ((a :: ·) <$> tail)

theorem eval_dedup [DecidableEq β] {eq : α → α → Expr n}
    (heq : ∀ a b, (eq a b).yes v ↔ d a = d b) (L : List α) :
    ((dedup eq L).eval v).map d = (L.map d).dedup := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hm : (Expr.any L fun b => eq b a).yes v ↔ d a ∈ L.map d := by
      simp only [Expr.yes_any, heq, List.mem_map]
    by_cases h : d a ∈ L.map d <;> simp [dedup, hm, h, ih]

private def insert (le : α → α → Expr n) (a : α) : List α → Branch n (List α)
  | [] => .ret [a]
  | b :: L => .test (le a b) (.ret (a :: b :: L)) ((b :: ·) <$> insert le a L)

private def sort (le : α → α → Expr n) : List α → Branch n (List α)
  | [] => .ret []
  | a :: L => sort le L >>= insert le a

variable [LinearOrder β] {le : α → α → Expr n}

private theorem eval_insert (hle : ∀ a b, (le a b).yes v ↔ d a ≤ d b)
    (a : α) (L : List α) :
    ((insert le a L).eval v).map d = (L.map d).orderedInsert (· ≤ ·) (d a) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    by_cases h : d a ≤ d b <;> simp [insert, hle, h, ih]

private theorem eval_sort (hle : ∀ a b, (le a b).yes v ↔ d a ≤ d b) (L : List α) :
    ((sort le L).eval v).map d = (L.map d).insertionSort (· ≤ ·) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [sort, eval_insert hle, ih]

end Branch

namespace Batch

def ordered (A : Batch n α) (le : α → α → Expr n) : Branch n (List α) := do
  let active ← Branch.keep Prod.fst A.entries
  let distinct ← Branch.dedup (fun a b => (le a b).both (le b a)) (active.map Prod.snd)
  Branch.sort le distinct

variable {A : Batch n α} {S : Finset β} {le : α → α → Expr n}

theorem Rep.ordered (h : A.Rep v d S) (ord : LinearOrder β)
    (hle : ∀ a b, (le a b).yes v ↔ ord.le (d a) (d b))
    (L : List β) (hn : L.Nodup) (hs : L.Pairwise ord.le) (hm : ∀ b, b ∈ L ↔ b ∈ S) :
    ((A.ordered le).eval v).map d = L := by
  let : LinearOrder β := ord
  have heq : ∀ a b, ((le a b).both (le b a)).yes v ↔ d a = d b := by
    intro a b
    rw [Expr.yes_both, hle, hle, ← le_antisymm_iff]
  simp only [Batch.ordered, Branch.eval_bindM, Branch.eval_sort hle, Branch.eval_dedup heq]
  have strict (l : List β) (hp : l.Pairwise (· ≤ ·)) (hu : l.Nodup) :
      l.Pairwise (· < ·) :=
    hp.imp₂ (fun _ _ hab hne => lt_of_le_of_ne hab hne) hu
  refine (strict _ (List.pairwise_insertionSort _ _)
    ((List.perm_insertionSort _ _).nodup_iff.mpr (List.nodup_dedup _))).eq_of_mem_iff
      (strict L hs hn) fun b => ?_
  simp only [List.mem_insertionSort, List.mem_dedup, hm, h b, Branch.eval_keep,
    List.map_map, List.mem_map, Function.comp_apply, List.mem_filter, decide_eq_true_eq, and_assoc]

theorem Rep.keys {A : Batch n (Site n)} {S : Finset Key}
    (h : A.Rep v (fun k => k.val v) S) :
    ((A.ordered Site.leE).eval v).map (fun k => k.val v) = Listing.enumerate S :=
  h.ordered (LinearOrder.lift' Listing.keyTuple Listing.keyTuple_injective)
    (fun a b => Site.yes_leE a b v) _ (Listing.nodup S) (Listing.key_order S)
    (fun _ => Listing.mem)

theorem Rep.records [r : Rank β] (h : A.Rep v d S)
    (hle : ∀ a b, (le a b).yes v ↔ r.order.le (d a) (d b)) :
    ((A.ordered le).eval v).map d = (Listing.enumerate S.attach).map Subtype.val := by
  refine h.ordered r.order hle _ ((Listing.nodup _).map Subtype.val_injective)
    (List.pairwise_map.mpr (Wall.record_order S)) fun b => ?_
  rw [← Wall.emit, Wall.emit_iff]
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun hb => ⟨⟨b, hb⟩, rfl⟩⟩

end Batch
end Lumii.PlaneCut.Ram.Unroll
