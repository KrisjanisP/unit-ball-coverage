import Lumii.PlaneCut.Ram.Halve.Trial
import Lumii.PlaneCut.Ram.Halve.Commit

/-!
Use the two complete trial sums for both choices: which discrepancy
each mask carries forward, and which of the two keys joins the result.
Equality selects the first key everywhere.
-/

namespace Lumii.PlaneCut.Ram.Halve
noncomputable section
open scoped Classical
open Input Rewrite Reduce Reduce.Table Pad

def start : Rule Unit :=
  ⟨3,0,0,0,.send () ⟨[.load 1,.load 0,.zero,.zero,.load 2,.load 1],[],[],[]⟩⟩

def rearrange : Rule Unit :=
  ⟨5,0,0,0,.send () ⟨[.load 0,.load 3,.load 2,.load 1,.load 0,.load 4],[],[],[]⟩⟩

def head (i m l : ℕ) (s : List ℝ) := (i:ℝ)::(m:ℝ)::(l:ℝ)::s

private theorem start_run (i m l : ℕ) (s L A S : List ℝ) :
    (Part.line start).Runs ⟨head i m l s,L,A,S⟩
      ⟨acc m l 0 0 ((i:ℝ)::(m:ℝ)::s),L,A,S⟩
      (Part.line start).size (23+s.length+L.length+A.length+S.length+(Part.line start).size) := by
  have h := Part.line_run start ⟨head i m l [],[],[],[]⟩
    ⟨acc m l 0 0 [i,m],[],[],[]⟩ ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  refine h.mono le_rfl ?_
  rw [Quad.join_size]
  simp only [Quad.size,head,List.length_cons,List.length_nil]; omega

private theorem rearrange_run (i m l : ℕ) (a b : ℝ) (s L A S : List ℝ) :
    (Part.line rearrange).Runs ⟨(l:ℝ)::a::b::(i:ℝ)::(m:ℝ)::s,L,A,S⟩
      ⟨(m:ℝ)::a::b::head i m l s,L,A,S⟩
      (Part.line rearrange).size
      (25+s.length+L.length+A.length+S.length+(Part.line rearrange).size) := by
  have h := Part.line_run rearrange ⟨[l,a,b,i,m],[],[],[]⟩
    ⟨(m:ℝ)::a::b::head i m l [],[],[],[]⟩ ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  refine h.mono le_rfl ?_
  rw [Quad.join_size]
  simp only [Quad.size,List.length_cons,List.length_nil]; omega

def orientation (l : ℕ) (X : Masks) (p : Key × Key) (R P : Pairs) :=
  choice p (trial l X R (p::P)) (trial l X R (p.swap::P))

def vote := ((((Part.line start).seq both).seq (Part.line rearrange)).seq commit).seq
  (Part.line keep)

theorem vote_run (i l : ℕ) (p : Key × Key) (R P : Pairs) (X : Masks) (s L A S : List ℝ) :
    let m := X.length
    let q := orientation l X p R P
    vote.Runs ⟨head i m l s,flatten key3 [p.1,p.2] ++ L,flatten (row (p::R) P) X ++ A,S⟩
      ⟨head i m l s,L,flatten (row R (q::P)) X ++ A,List.ofFn (key3 q.1) ++ S⟩
      (vote.size*(cost l X R (p::P)+1))
      (55+7*m+s.length+L.length+A.length+S.length+vote.size) := by
  let m := X.length
  let a := trial l X R (p::P)
  let b := trial l X R (p.swap::P)
  let q := choice p a b
  let T := flatten key3 [p.1,p.2] ++ L
  have h₀ := start_run i m l s T (flatten (row (p::R) P) X ++ A) S
  have h₁ := both_run l p R P X 0 0 ((i:ℝ)::(m:ℝ)::s) T A S
  simp only [zero_add] at h₁
  have h₂ := rearrange_run i m l a b s (flatten (pending p R P) X.reverse ++ T) A S
  have h₃ := commit_run p R P X a b (head i m l s) T A S
  have h₄ := keep_run p a b (head i m l s) L (flatten (row R (q::P)) X ++ A) S
  refine ((((h₀.join h₁).join h₂).join h₃).join h₄).mono ?_ ?_
  · have ht (n : ℕ) := Nat.le_mul_of_pos_right n (Nat.succ_pos (cost l X R (p::P)))
    have hc := Nat.mul_le_mul_left commit.size (Nat.add_le_add_right (count_le l X R (p::P)) 1)
    simp only [vote,Part.seq,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ht _) le_rfl)
      (ht _)) hc) (ht _)
  · simp only [vote,Part.seq,T,head,List.length_cons,List.length_nil,List.length_append,
      flatten_length,List.length_reverse,max_le_iff]
    omega

end
end Lumii.PlaneCut.Ram.Halve
