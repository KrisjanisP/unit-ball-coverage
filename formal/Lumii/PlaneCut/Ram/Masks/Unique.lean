import Lumii.PlaneCut.Ram.Masks.Insert
import Lumii.PlaneCut.Ram.Part.Laps

/-!
Fold from the right by reading the raw tape from the top. The state at
the loop head stores two counts: pending candidates and surviving rows.
One comparison visit and the corresponding return transfer together
cost at most one copy of the complete loop body.
-/

namespace Lumii.PlaneCut.Ram.Masks
noncomputable section
open scoped Classical
open Input Rewrite Reduce

def dedup := insert.times

theorem unique_le (X : Halve.Masks) : (Trace.unique X).1.length ≤ X.length := by
  rw [Trace.unique_eq_dedup]; exact (List.dedup_sublist _).length_le

theorem dedup_laps (L : List Key) (X : Halve.Masks) (hX : rowsOK L X)
    (i : ℕ) (s T A S : List ℝ) :
    let u := Trace.unique X
    dedup.Laps ⟨((X.length+i:ℕ):ℝ)::0::s,T,A,flatten (record L) X.reverse ++ S⟩
      ⟨(i:ℝ)::(u.1.length:ℝ)::s,T,flatten (record L) u.1 ++ A,S⟩
      (dedup.size*(X.length+u.2))
      (30+8*X.length+s.length+T.length+A.length+S.length+dedup.size) := by
  have hd : dedup.size = Part.countGate.size+insert.size := rfl
  induction X generalizing i S with
  | nil =>
    simp only [Trace.unique,List.reverse_nil,List.length_nil,Nat.zero_add,Nat.mul_zero,
      Nat.cast_zero,List.nil_append,show flatten (record L) [] = [] from rfl]
    intro u v b h
    exact h.mono (by omega) (le_max_right ..)
  | cons x X ih =>
    let Y := (Trace.unique X).1
    let D := List.ofFn (record L x)
    let c := Trace.countedMaskMem x Y
    have hy := unique_le X
    have hh : rowsOK L X := fun y h => hX y (List.mem_cons_of_mem _ h)
    have ht := ih hh (i+1) (D ++ S)
    have hb := insert_run L x Y (hX x List.mem_cons_self) (ok_unique hh) i s T A S
    have he : Part.countGate.eval ⟨[((i+1:ℕ):ℝ)],[],[],[]⟩ = (true,⟨[(i:ℝ)],[],[],[]⟩) := by
      rw [Part.countGate,Rule.eval,Tree.eval]
      split
      · rename_i h
        exact (not_le.mpr (show 0 < ((i+1:ℕ):ℝ) by positivity) ((Expr.yes_weak ..).mp h)).elim
      change (true,(⟨[((i+1:ℕ):ℝ)-1],[],[],[]⟩ : Stacks)) = _
      simp
    have hl := Part.lap (s := ⟨(Y.length:ℝ)::s,T,flatten (record L) Y ++ A,D ++ S⟩)
      ⟨rfl,rfl,rfl,rfl⟩ he hb
    have hr : flatten (record L) (x::X).reverse ++ S = flatten (record L) X.reverse ++ (D ++ S) := by
      simp only [D,List.reverse_cons,flatten,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.append_assoc]
    rw [hr,List.length_cons,show X.length+1+i = X.length+(i+1) by omega]
    refine (ht.join hl).mono ?_ ?_
    · change dedup.size*(X.length+(Trace.unique X).2)+(Part.countGate.size+insert.size*(c.2+1)) ≤
        dedup.size*(X.length+1+((Trace.unique X).2+c.2))
      have h := Nat.mul_le_mul_right c.2 (show insert.size ≤ dedup.size by omega)
      simp only [Nat.mul_add,Nat.mul_one]; omega
    · simp only [Quad.join,Quad.size,D,Y,List.length_cons,List.length_nil,List.length_append,
        List.length_ofFn,flatten_length,max_le_iff]; omega

theorem dedup_run (L : List Key) (X : Halve.Masks) (hX : rowsOK L X)
    (s T A S : List ℝ) :
    let u := Trace.unique X
    dedup.Runs ⟨(X.length:ℝ)::0::s,T,A,flatten (record L) X.reverse ++ S⟩
      ⟨(u.1.length:ℝ)::s,T,flatten (record L) u.1 ++ A,S⟩
      (dedup.size*(X.length+u.2+1))
      (30+8*X.length+s.length+T.length+A.length+S.length+dedup.size) := by
  let Y := (Trace.unique X).1
  have h := dedup_laps L X hX 0 s T A S
  have ht := Part.zero_times insert ⟨(Y.length:ℝ)::s,T,flatten (record L) Y ++ A,S⟩
  rw [Part.counted] at ht
  refine (h ht).mono ?_ ?_
  · rw [Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.le_add_right Part.countGate.size insert.size) _
  · have hd : dedup.size = Part.countGate.size+insert.size := rfl
    have hy := unique_le X
    simp only [Y,Quad.size,List.length_append,List.length_cons,flatten_length,max_le_iff]; omega

private def beginRows : Rule Unit :=
  ⟨1,0,0,0,.send () ⟨[.load 0,.zero],[],[],[]⟩⟩

private def endRows : Rule Unit :=
  ⟨2,0,0,0,.send () ⟨[.load 1,.load 0,.load 1],[],[],[]⟩⟩

def normalize := (((Part.line beginRows).seq dedup).seq (Part.line endRows)).seq strip

theorem normalize_run (L : List Key) (X : Halve.Masks) (hX : rowsOK L X)
    (s T A S : List ℝ) :
    let u := Trace.unique X
    normalize.Runs ⟨(X.length:ℝ)::(L.length:ℝ)::s,T,A,flatten (record L) X.reverse ++ S⟩
      ⟨(L.length:ℝ)::(u.1.length:ℝ)::s,T,flatten (Halve.row (adjacent L) []) u.1 ++ A,S⟩
      (normalize.size*(X.length+u.2+1))
      (32+8*X.length+s.length+T.length+A.length+S.length+normalize.size) := by
  let Y := (Trace.unique X).1
  have hy : Y.length ≤ X.length := unique_le X
  have h₀ := Part.line_run beginRows ⟨[X.length],[],[],[]⟩ ⟨[X.length,0],[],[],[]⟩
    ⟨(L.length:ℝ)::s,T,A,flatten (record L) X.reverse ++ S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  have h₁ := dedup_run L X hX ((L.length:ℝ)::s) T A S
  have h₂ := Part.line_run endRows ⟨[Y.length,L.length],[],[],[]⟩
    ⟨[Y.length,L.length,Y.length],[],[],[]⟩ ⟨s,T,flatten (record L) Y ++ A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  have h₃ := strip_run L Y ((L.length:ℝ)::(Y.length:ℝ)::s) T A S
  refine (((h₀.join h₁).join h₂).join h₃).mono ?_ ?_
  · have ht (n : ℕ) := Nat.le_mul_of_pos_right n (Nat.succ_pos (X.length+(Trace.unique X).2))
    simp only [normalize,Part.seq,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ht _) le_rfl) (ht _))
      (Nat.mul_le_mul_left _ (by omega))
  · simp only [normalize,Part.seq,Quad.join,Quad.size,List.length_cons,List.length_nil,
      List.length_append,List.length_reverse,flatten_length,max_le_iff]; omega

end
end Lumii.PlaneCut.Ram.Masks
