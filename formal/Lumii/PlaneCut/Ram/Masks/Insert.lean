import Lumii.PlaneCut.Ram.Masks.Find
import Lumii.PlaneCut.Ram.Masks.Pass

/-!
Use the count of visited records, not the table length, to put back
the scanned prefix. Then discard the candidate on a hit or prepend it
on a miss. The remaining raw candidates stay below the moved records.
-/

namespace Lumii.PlaneCut.Ram.Masks
noncomputable section
open scoped Classical
open Input Rewrite Reduce

def member := seek.seq restore

theorem member_run (L x : List Key) (X : Halve.Masks) (hx : normal L x)
    (hX : rowsOK L X) (s T A S : List ℝ) :
    let c := Trace.countedMaskMem x X
    member.Runs ⟨(X.length:ℝ)::0::0::code L x::s,T,flatten (record L) X ++ A,S⟩
      ⟨flag c.1::code L x::s,T,flatten (record L) X ++ A,S⟩
      (member.size*(c.2+1))
      (24+8*X.length+s.length+T.length+A.length+S.length+member.size) := by
  let c := Trace.countedMaskMem x X
  obtain ⟨H,Y,he,hl,hr⟩ := seek_run L x X hx hX 0 s T A S
  rw [Nat.zero_add,Nat.cast_zero] at hr
  have hu := restore_run L H (flag c.1::code L x::s) T (flatten (record L) Y ++ A) S
  have hv : flatten (record L) H ++ (flatten (record L) Y ++ A) =
      flatten (record L) X ++ A := by simp only [he,flatten,List.flatMap_append,List.append_assoc]
  rw [hv] at hu
  refine (hr.join hu).mono ?_ ?_
  · rw [← Nat.add_mul]
    exact Nat.mul_le_mul_left member.size (Nat.add_le_add_right hl _)
  · simp only [member,Part.seq,List.length_cons,List.length_append,flatten_length,max_le_iff]
    rw [he,List.length_append]; omega

private def takeRow : Rule Unit :=
  ⟨2,0,0,4,.send () ⟨[.load 4,.zero,.zero,.load 3,.load 2,.load 1,.load 0,.load 5,.load 4],
    [],[],[]⟩⟩

private def addRow : Rule Unit :=
  ⟨7,0,0,0,.test (.weak .one (.load 6))
    (.send () ⟨[.load 1,.load 0],[],[],[]⟩)
    (.send () ⟨[.load 1,.add (.load 0) .one],[],[.load 5,.load 4,.load 3,.load 2],[]⟩)⟩

def retainRow (x : List Key) (X : Halve.Masks) (b : Bool) := if b then X else x::X

private theorem add_run (L x : List Key) (X : Halve.Masks) (b : Bool) (i : ℕ)
    (s T A S : List ℝ) :
    let Y := retainRow x X b
    (Part.line addRow).Runs
      ⟨flag b::(List.ofFn (record L x) ++ (i:ℝ)::(X.length:ℝ)::s),T,flatten (record L) X ++ A,S⟩
      ⟨(i:ℝ)::(Y.length:ℝ)::s,T,flatten (record L) Y ++ A,S⟩ (Part.line addRow).size
      (27+4*X.length+s.length+T.length+A.length+S.length+(Part.line addRow).size) := by
  let one : Stacks := ⟨flag b::(List.ofFn (record L x) ++ [(i:ℝ),X.length]),[],[],[]⟩
  let out : Stacks := ⟨[i,(retainRow x X b).length],[],if b then [] else List.ofFn (record L x),[]⟩
  have he : addRow.eval one = ((),out) := by
    simp only [one,addRow,Rule.eval,Tree.eval,TapeSort.weak_branch]
    cases b
    · split
      · rename_i h; exact (not_le.mpr (show (0:ℝ) < 1 by norm_num) h).elim
      · simp only [out,retainRow,Bool.false_eq_true,ite_false,List.length_cons,Nat.cast_succ]; rfl
    · split
      · rfl
      · rename_i h; exact (h (le_refl (1:ℝ))).elim
  have h := Part.line_run addRow one out ⟨s,T,flatten (record L) X ++ A,S⟩
    ⟨rfl,rfl,rfl,rfl⟩ he
  have ho : (if b then [] else List.ofFn (record L x)) ++ (flatten (record L) X ++ A) =
      flatten (record L) (retainRow x X b) ++ A := by
    cases b
    · exact (List.append_assoc ..).symm
    · rfl
  dsimp only [Quad.join,out] at h
  rw [ho] at h
  refine h.mono le_rfl ?_
  simp only [Quad.size,one,List.length_cons,List.length_nil,List.length_append,List.length_ofFn,
    flatten_length]; omega

def insert := ((Part.line takeRow).seq member).seq (Part.line addRow)

theorem insert_run (L x : List Key) (X : Halve.Masks) (hx : normal L x) (hX : rowsOK L X)
    (i : ℕ) (s T A S : List ℝ) :
    let c := Trace.countedMaskMem x X
    let Y := retainRow x X c.1
    insert.Runs ⟨(i:ℝ)::(X.length:ℝ)::s,T,flatten (record L) X ++ A,List.ofFn (record L x) ++ S⟩
      ⟨(i:ℝ)::(Y.length:ℝ)::s,T,flatten (record L) Y ++ A,S⟩ (insert.size*(c.2+1))
      (30+8*X.length+s.length+T.length+A.length+S.length+insert.size) := by
  let v := List.ofFn (Halve.row (adjacent L) [] x) ++ (i:ℝ)::(X.length:ℝ)::s
  have ha := Part.line_run takeRow ⟨[i,X.length],[],[],List.ofFn (record L x)⟩
    ⟨(X.length:ℝ)::0::0::(List.ofFn (record L x) ++ [(i:ℝ),X.length]),[],[],[]⟩
    ⟨s,T,flatten (record L) X ++ A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  have hb := member_run L x X hx hX v T A S
  have hc := add_run L x X (Trace.countedMaskMem x X).1 i s T A S
  refine ((ha.join hb).join hc).mono ?_ ?_
  · have h (n : ℕ) := Nat.le_mul_of_pos_right n (Nat.succ_pos (Trace.countedMaskMem x X).2)
    simp only [insert,Part.seq,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (h _) le_rfl) (h _)
  · simp only [insert,Part.seq,Quad.join,Quad.size,v,List.length_cons,List.length_nil,
      List.length_append,List.length_ofFn,flatten_length,max_le_iff]; omega

end
end Lumii.PlaneCut.Ram.Masks
