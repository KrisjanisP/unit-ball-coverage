import Lumii.PlaneCut.Ram.Bundle
import Lumii.PlaneCut.Weighted.Leaf

/-!
Scalar slots for a bounded leaf. Reserve two positions per ordered pair
and mask both when there is no contact. A repeated point needs no
special treatment: the winner predicate depends only on the point.
-/

open Lumii.SphereChart Lumii.PlanarCandidates
namespace Lumii.PlaneCut.Ram.Leaf
noncomputable section
open Input Direct
open scoped Classical

abbrev Wire (n : ℕ) := Fin 5 → Expr n

structure Slot (n : ℕ) where
  valid : Expr n
  x : Expr n
  y : Expr n

variable {n : ℕ}

def decode (v : Fin n → ℝ) (e : Wire n) : Row :=
  ⟨(point ((e 0).val v) ((e 1).val v),(e 2).val v),(e 3).val v,(e 4).val v⟩

def Slot.pos (q : Slot n) (v : Fin n → ℝ) := point (q.x.val v) (q.y.val v)

def origin : Slot n := ⟨.one,.zero,.zero⟩

def rim (e : Wire n) : Slot n :=
  ⟨.one,markExpr.plug ![e 0,e 1,e 2],e 1⟩

def contacts (e f : Wire n) : List (Slot n) :=
  let g := ![e 0,e 1,e 2,f 0,f 1,f 2]
  [⟨Pair.valid.plug g,Pair.px.plug g,Pair.py.plug g⟩,
   ⟨Pair.valid.plug g,Pair.mx.plug g,Pair.my.plug g⟩]

def raw (W : List (Wire n)) :=
  origin :: (W.map rim ++ W.flatMap fun e => W.flatMap (contacts e))

def Covers (v : Fin n → ℝ) (x : Plane) (L : List (Slot n)) :=
  ∃ q ∈ L, q.valid.yes v ∧ x = q.pos v

variable (v : Fin n → ℝ) (x : Plane)

theorem covers_contacts (e f : Wire n) :
    Covers v x (contacts e f) ↔ x ∈ pairPoints (decode v e).key (decode v f).key := by
  let a := (decode v e).key
  let b := (decode v f).key
  let g := ![e 0,e 1,e 2,f 0,f 1,f 2]
  have hg : (fun i => (g i).val v) = Pair.input a b := by
    funext j; fin_cases j <;> rfl
  rw [← (pair_spec a b).2.1,List.mem_toFinset,← Pair.contacts_eq]
  change Covers v x [⟨Pair.valid.plug g,Pair.px.plug g,Pair.py.plug g⟩,
    ⟨Pair.valid.plug g,Pair.mx.plug g,Pair.my.plug g⟩] ↔ x ∈ Pair.contacts a b
  simp only [Covers,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,
    exists_eq_left,Slot.pos,Expr.yes,Expr.val_plug,hg,Pair.contacts,Expr.compute_eq]
  split <;> simp_all only [List.mem_dedup,List.mem_cons,List.not_mem_nil,or_false,
    true_and,false_and,or_self]

private theorem covers_flat {α : Type} (L : List α) (f : α → List (Slot n)) :
    Covers v x (L.flatMap f) ↔ ∃ z ∈ L, Covers v x (f z) := by
  simp only [Covers,List.mem_flatMap]
  grind

theorem covers_raw (D : Block) (W : List (Wire n)) (hw : W.map (decode v) = D.data) :
    Covers v x (raw W) ↔ x ∈ witnesses D.keys := by
  have ho : (origin : Slot n).pos v = 0 := (plane_eq_iff _ _).mpr ⟨rfl,rfl⟩
  have hr (e : Wire n) : (rim e).pos v = rightMark (decode v e).key := by
    rw [← mark_eq,mark,Expr.compute_eq,rim,Slot.pos,Expr.val_plug]
    have h : (fun i => (![e 0,e 1,e 2] i).val v) =
        ![(decode v e).key.1 0,(decode v e).key.1 1,(decode v e).key.2] := by
      funext i; fin_cases i <;> rfl
    rw [h]; rfl
  have hv (e : Wire n) : (rim e).valid.yes v := le_rfl
  have hh : (origin : Slot n).valid.yes v := le_rfl
  have hk (k : Key) : k ∈ D.keys ↔ ∃ e ∈ W, (decode v e).key = k := by
    rw [D.keys_eq,← hw,List.mem_toFinset,List.map_map,List.mem_map]
    rfl
  have hm (L : List (Slot n)) :
      Covers v x (origin :: (W.map rim ++ L)) ↔
      x = 0 ∨ (∃ e ∈ W, x = rightMark (decode v e).key) ∨ Covers v x L := by
    simp only [Covers,List.mem_cons,List.mem_append,List.mem_map,or_and_right,exists_or,
      exists_eq_left,hh,ho,true_and]
    grind
  simp only [raw,hm,covers_flat,covers_contacts,witnesses,Finset.mem_insert,Finset.mem_union,
    Finset.mem_image,Finset.mem_biUnion,hk]
  grind

def gate (u : Fin 10 → Expr n) (q : Slot n) : Slot n :=
  let a := ![u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,u 9,q.x,q.y,.zero]
  {q with valid := q.valid.both (Conflict.inside.plug a)}

theorem covers_gate (c : Cell) (u : Fin 10 → Expr n) (hu : ∀ i, (u i).val v = cellWords c i)
    (L : List (Slot n)) :
    Covers v x (L.map (gate u)) ↔ Covers v x L ∧ x ∈ c.expand.band.region := by
  have h (q : Slot n) : (gate u q).valid.yes v ↔
      q.valid.yes v ∧ q.pos v ∈ c.expand.band.region := by
    let a := ![u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,u 9,q.x,q.y,Expr.zero]
    have ha : (fun i => (a i).val v) = Conflict.input c.expand (q.pos v,0) := by
      funext i
      fin_cases i <;> first | rfl | exact hu _
    change (q.valid.both (Conflict.inside.plug a)).yes v ↔ _
    rw [Expr.yes_both,← Conflict.member_iff,Conflict.member,decide_eq_true_eq,Expr.compute_eq]
    simp only [Expr.yes,Expr.val_plug,ha]
  have he (q : Slot n) : (gate u q).pos v = q.pos v := rfl
  simp only [Covers,List.mem_map]
  grind

def fee (q : Slot n) (e : Wire n) : Expr n :=
  payExpr.plug ![e 0,e 1,e 2,e 3,e 4,q.x,q.y]

def total (W : List (Wire n)) (q : Slot n) : Expr n :=
  W.foldr (fun e z => (fee q e).add z) .zero

theorem total_val (D : Block) (W : List (Wire n)) (hw : W.map (decode v) = D.data)
    (q : Slot n) : (total W q).val v = D.score (q.pos v) := by
  have hf (e : Wire n) : (fee q e).val v = (decode v e).pay (q.pos v) := by
    rw [fee,Expr.val_plug,Row.pay,pay,Expr.compute_eq]
    apply congrArg payExpr.val
    funext i; fin_cases i <;> rfl
  rw [Block.score,← hw]
  clear hw
  induction W with
  | nil => rfl
  | cons e W ih =>
    change (fee q e).val v + (total W q).val v = _
    rw [hf,ih,List.map_cons,List.map_cons,List.sum_cons]

end
end Lumii.PlaneCut.Ram.Leaf
