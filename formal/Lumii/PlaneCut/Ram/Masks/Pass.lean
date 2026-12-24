import Lumii.PlaneCut.Ram.Masks.Code

/-! Restore the mask records and remove their identity words in counted passes. -/

namespace Lumii.PlaneCut.Ram.Masks
noncomputable section
open scoped Classical
open Input Rewrite Reduce

private theorem flat_empty (X : Halve.Masks) :
    X.flatMap (fun _ => ([] : List ℝ)) = [] :=
  List.flatMap_eq_nil_iff.mpr (by simp)

private def restoreRecord : Rule Unit :=
  ⟨1,0,0,4,.send () ⟨[.load 4],[],[.load 3,.load 2,.load 1,.load 0],[]⟩⟩

def restore : Part := Part.pass restoreRecord

theorem restore_run (L : List Key) (X : Halve.Masks) (s T A S : List ℝ) :
    restore.Runs ⟨(X.length:ℝ)::s,T,A,flatten (record L) X.reverse ++ S⟩
      ⟨s,T,flatten (record L) X ++ A,S⟩
      (restore.size*(X.length+1))
      (22+8*X.length+s.length+T.length+A.length+S.length+restore.size) := by
  let f : List Key → Stacks := fun x => ⟨[],[],[],List.ofFn (record L x)⟩
  let g : List Key → Stacks := fun x => ⟨[],[],List.ofFn (record L x),[]⟩
  have h : Part.Moves restoreRecord f g :=
    ⟨by intros; rfl,by intros; exact ⟨rfl,rfl,rfl,rfl⟩,by intros; rfl⟩
  have hf : Quad.batch f X.reverse = ⟨[],[],[],flatten (record L) X.reverse⟩ := by
    simp only [f,Quad.batch,flat_empty,flatten]
  have hg : Quad.batch g X = ⟨[],[],flatten (record L) X,[]⟩ := by
    simp only [g,Quad.batch,flat_empty,flatten]
  have hr := Part.pass_run h X.reverse ⟨s,T,A,S⟩
  rw [List.reverse_reverse,hf,hg,List.length_reverse] at hr
  refine hr.mono le_rfl ?_
  simp only [restore,Quad.size,flatten_length,List.length_reverse,List.length_nil]
  omega

private def duplicateCount : Rule Unit :=
  ⟨1,0,0,0,.send () ⟨[.load 0,.load 0],[],[],[]⟩⟩

private def parkRecord : Rule Unit :=
  ⟨1,0,4,0,.send () ⟨[.load 4],[],[],[.load 3,.load 2,.load 1,.load 0]⟩⟩

private theorem park_run (L : List Key) (X : Halve.Masks) (s T A S : List ℝ) :
    (Part.pass parkRecord).Runs ⟨(X.length:ℝ)::s,T,flatten (record L) X ++ A,S⟩
      ⟨s,T,A,flatten (record L) X.reverse ++ S⟩
      ((Part.pass parkRecord).size*(X.length+1))
      (21+8*X.length+s.length+T.length+A.length+S.length+(Part.pass parkRecord).size) := by
  let f : List Key → Stacks := fun x => ⟨[],[],List.ofFn (record L x),[]⟩
  let g : List Key → Stacks := fun x => ⟨[],[],[],List.ofFn (record L x)⟩
  have h : Part.Moves parkRecord f g :=
    ⟨by intros; rfl,by intros; exact ⟨rfl,rfl,rfl,rfl⟩,by intros; rfl⟩
  have hf : Quad.batch f X = ⟨[],[],flatten (record L) X,[]⟩ := by
    simp only [f,Quad.batch,flat_empty,flatten]
  have hg : Quad.batch g X.reverse = ⟨[],[],[],flatten (record L) X.reverse⟩ := by
    simp only [g,Quad.batch,flat_empty,flatten]
  have hr := Part.pass_run h X ⟨s,T,A,S⟩
  rw [hf,hg] at hr
  refine hr.mono le_rfl ?_
  simp only [Quad.size,flatten_length,List.length_reverse,List.length_nil]
  omega

private def dropIdentity : Rule Unit :=
  ⟨1,0,0,4,.send () ⟨[.load 4],[],[.load 2,.load 1,.load 0],[]⟩⟩

private theorem drop_run (L : List Key) (X : Halve.Masks) (s T A S : List ℝ) :
    (Part.pass dropIdentity).Runs ⟨(X.length:ℝ)::s,T,A,flatten (record L) X.reverse ++ S⟩
      ⟨s,T,flatten (Halve.row (adjacent L) []) X ++ A,S⟩
      ((Part.pass dropIdentity).size*(X.length+1))
      (21+7*X.length+s.length+T.length+A.length+S.length+(Part.pass dropIdentity).size) := by
  let f : List Key → Stacks := fun x => ⟨[],[],[],List.ofFn (record L x)⟩
  let g : List Key → Stacks := fun x => ⟨[],[],List.ofFn (Halve.row (adjacent L) [] x),[]⟩
  have h : Part.Moves dropIdentity f g := by
    refine ⟨by intros; rfl,by intros; exact ⟨rfl,rfl,rfl,rfl⟩,?_⟩
    intro n x
    dsimp only [f,g,Part.counted]
    rw [record_row]
    rfl
  have hf : Quad.batch f X.reverse = ⟨[],[],[],flatten (record L) X.reverse⟩ := by
    simp only [f,Quad.batch,flat_empty,flatten]
  have hg : Quad.batch g X = ⟨[],[],flatten (Halve.row (adjacent L) []) X,[]⟩ := by
    simp only [g,Quad.batch,flat_empty,flatten]
  have hr := Part.pass_run h X.reverse ⟨s,T,A,S⟩
  rw [List.reverse_reverse,hf,hg,List.length_reverse] at hr
  refine hr.mono le_rfl ?_
  simp only [Quad.size,flatten_length,List.length_reverse,List.length_nil]
  omega

def strip : Part :=
  ((Part.line duplicateCount).seq (Part.pass parkRecord)).seq (Part.pass dropIdentity)

theorem strip_run (L : List Key) (X : Halve.Masks) (s T A S : List ℝ) :
    strip.Runs ⟨(X.length:ℝ)::s,T,flatten (record L) X ++ A,S⟩
      ⟨s,T,flatten (Halve.row (adjacent L) []) X ++ A,S⟩
      (strip.size*(X.length+1))
      (30+8*X.length+s.length+T.length+A.length+S.length+strip.size) := by
  have ha := Part.line_run duplicateCount ⟨[X.length],[],[],[]⟩
    ⟨[X.length,X.length],[],[],[]⟩ ⟨s,T,flatten (record L) X ++ A,S⟩
    ⟨rfl,rfl,rfl,rfl⟩ rfl
  have hb := park_run L X ((X.length:ℝ)::s) T A S
  have hc := drop_run L X s T A S
  refine ((ha.join hb).join hc).mono ?_ ?_
  · simp only [strip,Part.seq,Nat.add_mul]
    rw [Nat.mul_succ (Part.line duplicateCount).size]
    omega
  · rw [Quad.join_size]
    simp only [strip,Part.seq,Quad.size,List.length_append,List.length_cons,
      List.length_nil,flatten_length,max_le_iff]
    omega

end
end Lumii.PlaneCut.Ram.Masks
