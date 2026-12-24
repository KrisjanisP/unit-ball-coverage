import Lumii.PlaneCut.Ram.Halve.Radix

/-!
Use the smaller trial score to commit the discrepancy of each row and
retain the corresponding key. Ties keep the first orientation.
-/

namespace Lumii.PlaneCut.Ram.Halve
noncomputable section
open scoped Classical
open Input Rewrite Reduce Reduce.Table Pad

def choice (p : Key × Key) (a b : ℝ) := if a ≤ b then p else p.swap

private def vote : Rule Unit :=
  ⟨3,4,0,0,.test (.weak (.load 1) (.load 0))
    (.send () ⟨[.load 2,.load 1,.load 0],[],[.load 3,.load 4,.load 5],[]⟩)
    (.send () ⟨[.load 2,.load 1,.load 0],[],[.load 3,.load 4,.load 6],[]⟩)⟩

def commit : Part := (Part.line vote).times

private theorem vote_run (p : Key × Key) (R P : Pairs) (x : List Key) (i a b : ℝ)
    (s L A S : List ℝ) :
    (Part.line vote).Runs ⟨i::a::b::s,List.ofFn (pending p R P x) ++ L,A,S⟩
      ⟨i::a::b::s,L,List.ofFn (row R (choice p a b::P) x) ++ A,S⟩
      (Part.line vote).size (27+s.length+L.length+A.length+S.length+(Part.line vote).size) := by
  have h := Part.line_run vote ⟨[i,a,b],List.ofFn (pending p R P x),[],[]⟩
    ⟨[i,a,b],[],List.ofFn (row R (choice p a b::P) x),[]⟩ ⟨s,L,A,S⟩
    ⟨rfl,rfl,rfl,rfl⟩ (by
      simp only [Rule.eval,vote,Tree.eval,TapeSort.weak_branch]
      split
      · rename_i h
        change a ≤ b at h
        rw [choice,ite_eq_left h]
        rfl
      · rename_i h
        change ¬ a ≤ b at h
        rw [choice,ite_eq_right h]
        rfl)
  refine h.mono le_rfl ?_
  simp only [Quad.join,Quad.size,List.length_append,List.length_cons,List.length_nil,
    List.length_ofFn]
  omega

private theorem commit_forward (p : Key × Key) (R P : Pairs) (Y : Masks) (a b : ℝ)
    (s L A S : List ℝ) :
    commit.Runs ⟨(Y.length:ℝ)::a::b::s,flatten (pending p R P) Y ++ L,A,S⟩
      ⟨a::b::s,L,flatten (row R (choice p a b::P)) Y.reverse ++ A,S⟩
      (commit.size*(Y.length+1))
      (30+7*Y.length+s.length+L.length+A.length+S.length+commit.size) := by
  have hc : commit.size = Part.countGate.size+(Part.line vote).size := rfl
  induction Y generalizing A with
  | nil =>
    have h := Part.zero_times (Part.line vote) ⟨a::b::s,L,A,S⟩
    simp only [List.reverse_nil,flatten,List.flatMap_nil,List.nil_append,List.length_nil,
      Nat.cast_zero,Nat.zero_add,Nat.mul_one]
    refine h.mono (by omega) ?_
    simp only [Quad.size,List.length_cons]
    omega
  | cons x Y ih =>
    let D := List.ofFn (row R (choice p a b::P) x)
    have ht := ih (D ++ A)
    have hb := vote_run p R P x Y.length a b s (flatten (pending p R P) Y ++ L) A S
    have hin : flatten (pending p R P) (x::Y) ++ L =
        List.ofFn (pending p R P x) ++ (flatten (pending p R P) Y ++ L) :=
      List.append_assoc ..
    have hout : flatten (row R (choice p a b::P)) (x::Y).reverse ++ A =
        flatten (row R (choice p a b::P)) Y.reverse ++ (D ++ A) := by
      simp only [D,List.reverse_cons,flatten,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.append_assoc]
    rw [hin,hout,List.length_cons]
    have step := Part.succ_times (p := Part.line vote) Y.length
      (x := ⟨a::b::s,List.ofFn (pending p R P x) ++ (flatten (pending p R P) Y ++ L),A,S⟩)
      (y := ⟨a::b::s,flatten (pending p R P) Y ++ L,D ++ A,S⟩) hb ht
    refine step.mono ?_ ?_
    · rw [Nat.mul_succ commit.size (Y.length+1)]
      omega
    · simp only [Quad.size,D,List.length_cons,List.length_append,List.length_ofFn,
        flatten_length,max_le_iff]
      omega

theorem commit_run (p : Key × Key) (R P : Pairs) (X : Masks) (a b : ℝ) (s L A S : List ℝ) :
    commit.Runs ⟨(X.length:ℝ)::a::b::s,flatten (pending p R P) X.reverse ++ L,A,S⟩
      ⟨a::b::s,L,flatten (row R (choice p a b::P)) X ++ A,S⟩
      (commit.size*(X.length+1))
      (30+7*X.length+s.length+L.length+A.length+S.length+commit.size) := by
  simpa only [List.length_reverse,List.reverse_reverse] using commit_forward p R P X.reverse a b s L A S

def keep : Rule Unit :=
  ⟨2,6,0,0,.test (.weak (.load 1) (.load 0))
    (.send () ⟨[],[],[],[.load 2,.load 3,.load 4]⟩)
    (.send () ⟨[],[],[],[.load 5,.load 6,.load 7]⟩)⟩

theorem keep_run (p : Key × Key) (a b : ℝ) (s L A S : List ℝ) :
    (Part.line keep).Runs ⟨a::b::s,flatten key3 [p.1,p.2] ++ L,A,S⟩
      ⟨s,L,A,List.ofFn (key3 (choice p a b).1) ++ S⟩
      (Part.line keep).size (28+s.length+L.length+A.length+S.length+(Part.line keep).size) := by
  have h := Part.line_run keep ⟨[a,b],flatten key3 [p.1,p.2],[],[]⟩
    ⟨[],[],[],List.ofFn (key3 (choice p a b).1)⟩ ⟨s,L,A,S⟩
    ⟨rfl,rfl,rfl,rfl⟩ (by
      simp only [Rule.eval,keep,Tree.eval,TapeSort.weak_branch]
      split
      · rename_i h
        change a ≤ b at h
        rw [choice,ite_eq_left h]
        rfl
      · rename_i h
        change ¬ a ≤ b at h
        rw [choice,ite_eq_right h]
        rfl)
  refine h.mono le_rfl ?_
  simp only [Quad.join,Quad.size,List.length_append,List.length_cons,List.length_nil,flatten_length]
  omega

end
end Lumii.PlaneCut.Ram.Halve
