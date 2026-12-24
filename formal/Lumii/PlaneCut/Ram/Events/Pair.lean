import Lumii.PlaneCut.Ram.Events.Slots
import Lumii.PlaneCut.Ram.TapeSort.Order
import Lumii.PlaneCut.Ram.Part.Transfer

/-!
Compile both possible contacts of a row. Equal times within one row
produce a single record; equal times on different rows stay separate.
Each emitted record carries the full row. The count is updated in the
same rule and the row itself is restored to the caller's tape.
-/

namespace Lumii.PlaneCut.Ram.Events
noncomputable section
open Input Direct Rewrite TapeSort

def cut (z : Segment) := List.ofFn (cutWords (.edge z))

def records (z : Segment) (r : Row) := (Ram.hits z r.key).map fun t => (t,r)

def raw (z : Segment) (X : List Row) := X.flatMap (records z)

theorem raw_bound (z : Segment) (X : List Row) : (raw z X).length ≤ 2*X.length := by
  induction X with
  | nil => simp [raw]
  | cons r X ih =>
    change (records z r ++ raw z X).length ≤ _
    have ht := (z.hits_spec r.key).2.2
    rw [List.length_append,records,List.length_map,hits_eq,List.length_cons]
    omega

private def choose {n : ℕ} (g h x y : Expr n) (out : List (Expr n) → Tree Unit n) :=
  Tree.test g
    (.test h (.test ((x.weak y).both (y.weak x)) (out [y]) (out [x,y])) (out [x]))
    (.test h (out [y]) (out []))

private theorem choose_eval {n : ℕ} (g h x y : Expr n) (out : List (Expr n) → Tree Unit n)
    (v : Fin n → ℝ) (F : List ℝ → Stacks)
    (ho : ∀ L, (out L).eval v = ((),F (L.map fun e => e.val v))) :
    (choose g h x y out).eval v =
      ((),F (((if 1 ≤ g.val v then [x.val v] else []) ++
        (if 1 ≤ h.val v then [y.val v] else [])).dedup)) := by
  have he : (1 ≤ ((x.weak y).both (y.weak x)).val v) ↔ x.val v = y.val v := by
    change Expr.yes _ _ ↔ _
    rw [Expr.yes_both,Expr.yes_weak,Expr.yes_weak,le_antisymm_iff]
  by_cases hg : 1 ≤ g.val v <;> by_cases hh : 1 ≤ h.val v <;>
    by_cases ht : x.val v = y.val v <;>
    simp [choose,Tree.eval,hg,hh,he,ht,ho]

private def fields : Fin 9 → Expr 13 :=
  ![.load 10,.load 9,.load 8,.load 7,.load 6,.load 5,.load 4,.load 3,.load 2]

private def row : List (Expr 13) := [.load 4,.load 3,.load 2,.load 1,.load 0]
private def segment : List (Expr 13) := [.load 10,.load 9,.load 8,.load 7,.load 6,.load 5]

private def incr : ℕ → Expr 13
  | 0 => .load 11
  | k+1 => .add (incr k) .one

private def send (ts : List (Expr 13)) : Tree Unit 13 :=
  .send () ⟨.load 12 :: incr ts.length :: segment,ts.flatMap (fun t => t::row),[],row⟩

def emitRule : Rule Unit :=
  ⟨8,0,5,0,choose ((keep true).plug fields) ((keep false).plug fields)
    ((time true).plug fields) ((time false).plug fields) send⟩

private def src (n : ℕ) (e : ℝ) (z : Segment) (r : Row) : Stacks :=
  ⟨(n:ℝ)::e::cut z,[],List.ofFn (rowWords r),[]⟩

private def dst (n : ℕ) (e : ℝ) (z : Segment) (r : Row) (T : List ℝ) : Stacks :=
  ⟨(n:ℝ)::(e+T.length)::cut z,flatten event6 (T.map fun t => (t,r)),[],List.ofFn (rowWords r)⟩

private theorem incr_val (v : Fin 13 → ℝ) (k : ℕ) :
    (incr k).val v = v 11+k := by
  induction k with
  | zero => rw [Nat.cast_zero,add_zero]; rfl
  | succ k ih => rw [incr,Expr.val,ih,Nat.cast_succ,← add_assoc]; rfl

private theorem send_eval (n : ℕ) (e : ℝ) (z : Segment) (r : Row) (T : List (Expr 13)) :
    let v := (src n e z r).inputs 13
    (send T).eval v = ((),dst n e z r (T.map fun t => t.val v)) := by
  let v := (src n e z r).inputs 13
  have ht : (T.flatMap fun t => t::row).map (fun t => t.val v) =
      flatten event6 ((T.map fun t => t.val v).map fun t => (t,r)) := by
    induction T with
    | nil => rfl
    | cons t T ih =>
      rw [List.flatMap_cons,List.map_append,ih,List.map_cons,List.map_cons,List.map_cons,flat_cons]
      rfl
  simp only [send,Tree.eval,Quad.map,dst,List.map_cons,List.map_nil,List.length_map,incr_val]
  rw [ht]
  rfl

private theorem eval_emit (n : ℕ) (e : ℝ) (z : Segment) (r : Row) :
    emitRule.eval (src n e z r) = ((),dst n e z r (Ram.hits z r.key)) := by
  let v := (src n e z r).inputs 13
  have hv : (fun i => (fields i).val v) = input z r.key := by
    funext j; fin_cases j <;> rfl
  have h := choose_eval ((keep true).plug fields) ((keep false).plug fields)
    ((time true).plug fields) ((time false).plug fields) send v (dst n e z r) (send_eval n e z r)
  simp only [Expr.val_plug,hv] at h
  rw [← slots_eq]
  exact h

theorem emit_row (n : ℕ) (e : ℝ) (z : Segment) (r : Row) (s L A S : List ℝ) :
    (Part.line emitRule).Runs
      ⟨(n:ℝ)::e::(cut z ++ s),L,List.ofFn (rowWords r) ++ A,S⟩
      ⟨(n:ℝ)::(e+(records z r).length)::(cut z ++ s),flatten event6 (records z r) ++ L,
        A,List.ofFn (rowWords r) ++ S⟩
      (Part.line emitRule).size (33+s.length+L.length+A.length+S.length+(Part.line emitRule).size) := by
  have h := Part.line_run emitRule _ _ ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ (eval_emit n e z r)
  rw [records,List.length_map]
  refine h.mono le_rfl ?_
  rw [Quad.join_size]
  simp only [Quad.size,src,cut,List.length_ofFn,List.length_nil,List.length_cons]
  omega

end
end Lumii.PlaneCut.Ram.Events
