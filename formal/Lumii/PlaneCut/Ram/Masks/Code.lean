import Lumii.PlaneCut.Ram.Halve.Radix
import Lumii.PlaneCut.Trace.Dedup

/-!
Use the common slot order for a binary fraction identifying a filter.
The identity word and the sign word have different purposes: two
different filters can have the same differences on all pairs.
-/

namespace Lumii.PlaneCut.Ram.Masks
noncomputable section
open scoped Classical
open Input Rewrite Reduce Halve

def binary (p : Key → Bool) : List Key → ℝ
  | [] => 0
  | k::L => ((if p k then 1 else 0)+binary p L)/2

theorem binary_bound (p : Key → Bool) (L : List Key) :
    0 ≤ binary p L ∧ binary p L < 1 := by
  induction L with
  | nil => norm_num [binary]
  | cons k L ih =>
    rw [binary]
    split <;> constructor <;> linarith

theorem binary_iff (p q : Key → Bool) (L : List Key) :
    binary p L = binary q L ↔ ∀ k ∈ L, p k = q k := by
  induction L with
  | nil => simp [binary]
  | cons k L ih =>
    rw [binary,binary,List.forall_mem_cons,← ih]
    obtain ⟨hl,hu⟩ := binary_bound p L
    obtain ⟨hl',hu'⟩ := binary_bound q L
    cases hp : p k <;> cases hq : q k <;> norm_num <;> linarith

def normal (L x : List Key) := ∃ p : Key → Bool, x = L.filter p
def code (L x : List Key) := binary x.contains L

theorem code_filter (L : List Key) (p : Key → Bool) :
    code L (L.filter p) = binary p L := by
  apply (binary_iff ..).mpr
  intro k hk
  exact Bool.eq_iff_iff.mpr (by simp [List.mem_filter,hk])

theorem code_iff {L x y : List Key} (hx : normal L x) (hy : normal L y) :
    code L x = code L y ↔ x = y := by
  constructor
  · obtain ⟨p,rfl⟩ := hx
    obtain ⟨q,rfl⟩ := hy
    rw [code_filter,code_filter,binary_iff]
    exact List.filter_congr
  · exact congrArg _

def record (L x : List Key) : Fin 4 → ℝ :=
  ![code L x,radix x (adjacent L),(Table.listMixed (adjacent L) x:ℝ),0]

theorem record_row (L x : List Key) :
    List.ofFn (record L x) = code L x :: List.ofFn (Halve.row (adjacent L) [] x) := rfl

def flag (b : Bool) : ℝ := if b then 1 else 0

def rowsOK (L : List Key) (X : Halve.Masks) := ∀ x ∈ X, normal L x

theorem ok_unique {L : List Key} {X : Halve.Masks} (h : rowsOK L X) :
    rowsOK L (Trace.unique X).1 := by
  rw [Trace.unique_eq_dedup]
  exact fun x hx => h x (List.mem_dedup.mp hx)

end
end Lumii.PlaneCut.Ram.Masks
