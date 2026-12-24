import Lumii.PlaneCut.Trace.Envelope
import Lumii.PlaneCut.Trace.Dedup
import Lumii.PlaneCut.Trace.Masks

/-!
Use the same slot order for every row of both families. The row
representation is a list of selected slots, not a predicate or set.
Converting to sets is used only to compare with the geometric contract.
-/

namespace Lumii.PlaneCut.Trace
noncomputable section
open scoped Classical
open Envelope

variable {K Q R : Type} [Channels K] {P : Test K Q} {S : Test K R} {m : Mode}

namespace Recipe

def rows (a : Recipe m K) (L : List K) : List (List K) :=
  (a.build L).map fun g => L.filter g.read

theorem rows_normal (a : Recipe m K) (L : List K) (x : List K) (hx : x ∈ a.rows L) :
    ∃ p : K → Bool, x = L.filter p := by
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨g.read,rfl⟩

theorem length_le (a : Recipe m K) (L : List K) :
    (a.rows L).length ≤ a.budget.atSize L.length := by
  rw [rows,List.length_map]
  exact (a.size_work L).trans (a.work_le L)

/-- In addition to building the list, pay for every circuit at every
slot, one traversal per row, and one row header. -/
def material (a : Recipe m K) (L : List K) :=
  a.work L + ((a.build L).map fun g => 1 + L.length * (g.ticks+1)).sum

def rowBudget (a : Recipe m K) :=
  a.budget + a.budget * (1 + input * constant (a.width+1))

theorem material_le (a : Recipe m K) (L : List K) :
    a.material L ≤ a.rowBudget.atSize L.length := by
  have h := List.sum_le_sum (l := a.build L)
    (f := fun g => 1 + L.length * (g.ticks+1))
    (g := fun _ => 1 + L.length * (a.width+1))
    (fun g hg => Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (a.ticks_le L g hg) _)) _)
  rw [List.map_const', List.sum_replicate, smul_eq_mul] at h
  have n := (a.size_work L).trans (a.work_le L)
  exact plus (a.work_le L) (h.trans (times n
    (plus (unit _) (times (var _) (fixed (a.width+1) _)))))

def mergeRows [DecidableEq K] (a b : Recipe m K) (L : List K) : List (List K) × ℕ :=
  let x := a.rows L
  let y := b.rows L
  let u := unique (x ++ y)
  (u.1,a.material L + b.material L + x.length + y.length + u.2)

def fullBudget (a b : Recipe m K) :=
  let n := 1 + (a.budget + b.budget)
  a.rowBudget + b.rowBudget + a.budget + b.budget + input * (n*n)

theorem mergeRows_spec [DecidableEq K] (a b : Recipe m K) (L : List K) :
    (a.mergeRows b L).1 = (a.rows L ++ b.rows L).dedup ∧
    ((a.mergeRows b L).1.map (fun x => (↑x.toFinset : Set K))).Nodup ∧
    (a.mergeRows b L).2 ≤ (a.fullBudget b).atSize L.length := by
  obtain ⟨eq,h,hn⟩ := unique_spec L (a.rows L ++ b.rows L) (by
    intro x hx
    exact (List.mem_append.mp hx).elim (a.rows_normal L x) (b.rows_normal L x))
  rw [List.length_append,sq] at h
  have n := plus (unit _) (plus (a.length_le L) (b.length_le L))
  exact ⟨eq,hn,plus (plus (plus (plus (a.material_le L) (b.material_le L))
    (a.length_le L)) (b.length_le L)) (h.trans (times (var_one _) (times n n)))⟩

theorem row_length [DecidableEq K] (a b : Recipe m K) (L : List K) :
    ∀ x ∈ (a.mergeRows b L).1, x.length ≤ L.length := by
  intro x hx
  rw [(a.mergeRows_spec b L).1,List.mem_dedup] at hx
  obtain ⟨p,rfl⟩ := (List.mem_append.mp hx).elim (a.rows_normal L x) (b.rows_normal L x)
  exact List.length_filter_le _ _

end Recipe

theorem Patterns.rows_support (D : Patterns P m) (L : List K) :
    ((D.recipe.rows L).map List.toFinset).toFinset = D.encode L := by
  rw [Patterns.encode,← D.realizes, Recipe.list,Recipe.rows,List.map_map,List.map_map]
  apply congrArg List.toFinset
  apply List.map_congr_left
  intro g _
  ext k
  simp [Gate.holds]

/-- The two-family evaluator constructs exactly the catalogue masks,
including any spurious masks allowed by coverage. There are no duplicate
supports, even on a list with repeated slots. -/
theorem Patterns.materialize_spec (D : Patterns P m) (B : Patterns S m) (L : List K) :
    let u := D.recipe.mergeRows B.recipe L
    let sets := u.1.map (fun x => (↑x.toFinset : Set K))
    sets.toFinset = ((D.join B).masks L) ∧ sets.Nodup ∧
      u.2 ≤ (D.recipe.fullBudget B.recipe).atSize L.length := by
  obtain ⟨eq,hn,h⟩ := D.recipe.mergeRows_spec B.recipe L
  refine ⟨?_,hn,h⟩
  simp only [eq,Patterns.join,← D.rows_support,← B.rows_support]
  ext U
  simp only [List.mem_toFinset,List.mem_map,List.mem_dedup,List.mem_append,
    Finset.mem_map,Finset.mem_union,Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r.toFinset,hr.imp (fun h => ⟨r,h,rfl⟩) (fun h => ⟨r,h,rfl⟩),rfl⟩
  · rintro ⟨s,(⟨r,h,rfl⟩|⟨r,h,rfl⟩),rfl⟩
    · exact ⟨r,Or.inl h,rfl⟩
    · exact ⟨r,Or.inr h,rfl⟩

end
end Lumii.PlaneCut.Trace
