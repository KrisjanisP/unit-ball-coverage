import Lumii.PlaneCut.Ram.Masks.Code

/-!
Scan only up to the first match. Transferring even a single extra
suffix would not in general be paid for by the membership counter.
The number of visited records controls the restoring pass.
-/

namespace Lumii.PlaneCut.Ram.Masks
noncomputable section
open scoped Classical
open Input Rewrite Reduce

def visit : Rule Unit :=
  let out : List (Expr 8) := [.load 3,.load 2,.load 1,.load 0]
  let k := (Expr.load (6 : Fin 8)).add .one
  ⟨4,0,4,0,.test (.both (.weak (.load 3) (.load 4)) (.weak (.load 4) (.load 3)))
    (.send () ⟨[.zero,k,.one,.load 4],[],[],out⟩)
    (.send () ⟨[.load 7,k,.zero,.load 4],[],[],out⟩)⟩

def seek := (Part.line visit).times

private theorem visit_eval (L x y : List Key) (hx : normal L x) (hy : normal L y) (r j : ℕ) :
    let b := (Trace.countedMaskEq x y).1
    visit.eval ⟨[(r:ℝ),j,0,code L x],[],List.ofFn (record L y),[]⟩ =
      ((),⟨[if b then 0 else (r:ℝ),((j+1:ℕ):ℝ),flag b,code L x],
        [],[],List.ofFn (record L y)⟩) := by
  simp only [visit,Rule.eval,Tree.eval,Nat.cast_succ,flag]
  have he := (code_iff hy hx).trans (eq_comm.trans (Trace.countedMaskEq_true x y).symm)
  split
  · rename_i h
    obtain ⟨hl,hr⟩ := (Expr.yes_both ..).mp h
    have ht := he.mp (le_antisymm ((Expr.yes_weak ..).mp hl) ((Expr.yes_weak ..).mp hr))
    rw [ite_eq_left ht,ite_eq_left ht]; rfl
  · rename_i h
    have ht : ¬ (Trace.countedMaskEq x y).1 = true := fun e => h ((Expr.yes_both ..).mpr
      ⟨(Expr.yes_weak ..).mpr (he.mpr e).le,(Expr.yes_weak ..).mpr (he.mpr e).ge⟩)
    rw [ite_eq_right ht,ite_eq_right ht]; rfl

theorem seek_run (L x : List Key) (X : Halve.Masks) (hx : normal L x)
    (hX : rowsOK L X) (j : ℕ) (s T A S : List ℝ) :
    let c := Trace.countedMaskMem x X
    ∃ H Y : Halve.Masks, X = H ++ Y ∧ H.length ≤ c.2 ∧
      seek.Runs ⟨(X.length:ℝ)::(j:ℝ)::0::code L x::s,T,flatten (record L) X ++ A,S⟩
        ⟨((j+H.length:ℕ):ℝ)::flag c.1::code L x::s,T,flatten (record L) Y ++ A,
          flatten (record L) H.reverse ++ S⟩
        (seek.size*(H.length+1))
        (24+4*X.length+s.length+T.length+A.length+S.length+seek.size) := by
  have hs : seek.size = Part.countGate.size+(Part.line visit).size := rfl
  induction X generalizing j S with
  | nil =>
    refine ⟨[],[],rfl,by simp,?_⟩
    have h := Part.zero_times (Part.line visit) ⟨(j:ℝ)::0::code L x::s,T,A,S⟩
    simp only [Trace.countedMaskMem,List.reverse_nil,List.length_nil,Nat.cast_zero,
      show flatten (record L) [] = [] from rfl,List.nil_append,flag,Bool.false_eq_true,
      ite_false,Nat.add_zero,Nat.zero_add,Nat.mul_one]
    refine h.mono (by omega) ?_
    simp only [Quad.size,List.length_cons]; omega
  | cons y X ih =>
    let r := X.length
    let D := List.ofFn (record L y)
    let W := flatten (record L) X ++ A
    have hy := hX y List.mem_cons_self
    have hi : flatten (record L) (y::X) ++ A = D ++ W := List.append_assoc ..
    have ho (H : Halve.Masks) :
        flatten (record L) (y::H).reverse ++ S = flatten (record L) H.reverse ++ (D ++ S) := by
      simp only [D,List.reverse_cons,flatten,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.append_assoc]
    have hb := Part.line_run visit _ _ ⟨s,T,W,S⟩ ⟨rfl,rfl,rfl,rfl⟩ (visit_eval L x y hx hy r j)
    have hg : Part.countGate.eval ⟨[((r+1:ℕ):ℝ)],[],[],[]⟩ =
        (true,⟨[(r:ℝ)],[],[],[]⟩) := by
      rw [Part.countGate,Rule.eval,Tree.eval]
      split
      · rename_i h
        exact (not_le.mpr (show 0 < ((r+1:ℕ):ℝ) by positivity) ((Expr.yes_weak ..).mp h)).elim
      change (true,(⟨[((r+1:ℕ):ℝ)-1],[],[],[]⟩ : Stacks)) = _
      simp
    let B : Stacks := ⟨(j:ℝ)::0::code L x::s,T,D ++ W,S⟩
    rw [hi,List.length_cons,Trace.countedMaskMem]
    cases he : (Trace.countedMaskEq x y).1 with
    | true =>
      refine ⟨[y],X,rfl,by simp,?_⟩
      simp only [he,ite_true,flag] at hb
      have ht := Part.zero_times (Part.line visit) ⟨((j+1:ℕ):ℝ)::1::code L x::s,T,W,D ++ S⟩
      rw [Part.counted,Nat.cast_zero] at ht
      have h := Part.next (s := B) ⟨rfl,rfl,rfl,rfl⟩ hg hb ht
      simp only [List.length_cons,List.length_nil,ite_true,flag]
      refine h.mono (by rw [Nat.mul_succ]; omega) ?_
      simp only [Quad.join,Quad.size,B,D,W,List.length_cons,List.length_nil,
        List.length_append,List.length_ofFn,flatten_length,max_le_iff]
      omega
    | false =>
      obtain ⟨H,Y,hh,hl,ht⟩ := ih (fun z hz => hX z (List.mem_cons_of_mem _ hz)) (j+1) (D ++ S)
      refine ⟨y::H,Y,by rw [hh,List.cons_append],?_,?_⟩
      · simp only [Bool.false_eq_true,ite_false,List.length_cons]; omega
      simp only [he,flag,Bool.false_eq_true,ite_false] at hb
      have h := Part.next (s := B) ⟨rfl,rfl,rfl,rfl⟩ hg hb ht
      simp only [Bool.false_eq_true,ite_false,ho,List.length_cons]
      rw [show j+(H.length+1) = j+1+H.length by omega]
      refine h.mono ?_ ?_
      · rw [Nat.mul_succ seek.size (H.length+1)]; omega
      · simp only [Quad.join,Quad.size,B,D,W,List.length_cons,List.length_nil,
          List.length_append,List.length_ofFn,flatten_length,max_le_iff]
        omega

end
end Lumii.PlaneCut.Ram.Masks
