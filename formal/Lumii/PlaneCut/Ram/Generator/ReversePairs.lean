import Lumii.PlaneCut.Ram.Masks.Code

/-! Reverse the order of the pairs without swapping either pair's keys. -/

namespace Lumii.PlaneCut.Ram.Generator
noncomputable section
open Input Rewrite Reduce Pad

private def pairHeader : Rule Unit :=
  let l : Expr 2 := .load 0
  let half := l.div (.add .one .one)
  ⟨2,0,0,0,.send () ⟨[half,half,.zero,.zero,.zero,.zero,.load 1,l],[],[],[]⟩⟩

private def movePair : Rule Unit :=
  ⟨1,6,0,0,.send () ⟨[.load 0],[],[.load 1,.load 2,.load 3,.load 4,.load 5,.load 6],[]⟩⟩

def reversePairs : Part := (Part.line pairHeader).seq (Part.pass movePair)

private theorem movePair_run (R : Halve.Pairs) (s T A S : List ℝ) :
    let p := Part.pass movePair
    p.Runs ⟨(R.length:ℝ)::s,flatten key3 (slots R) ++ T,A,S⟩
      ⟨s,T,flatten key3 (slots R.reverse) ++ A,S⟩
      (p.size*(R.length+1))
      (21+12*R.length+s.length+T.length+A.length+S.length+p.size) := by
  let words : Key × Key → List ℝ := fun p => List.ofFn (key3 p.1) ++ List.ofFn (key3 p.2)
  let f : Key × Key → Stacks := fun p => ⟨[],words p,[],[]⟩
  let g : Key × Key → Stacks := fun p => ⟨[],[],words p,[]⟩
  have h : Part.Moves movePair f g :=
    ⟨by intros; rfl,by intros; exact ⟨rfl,rfl,rfl,rfl⟩,by intros; rfl⟩
  have he (L : Halve.Pairs) : L.flatMap words = flatten key3 (slots L) := by
    rw [flatten,slots,List.flatMap_assoc]
    rfl
  have hn (L : Halve.Pairs) : L.flatMap (fun _ => ([] : List ℝ)) = [] :=
    List.flatMap_eq_nil_iff.mpr (by simp)
  have hf : Quad.batch f R = ⟨[],flatten key3 (slots R),[],[]⟩ := by
    simp only [f,Quad.batch,he,hn]
  have hg : Quad.batch g R.reverse = ⟨[],[],flatten key3 (slots R.reverse),[]⟩ := by
    simp only [g,Quad.batch,he,hn]
  have hr := Part.pass_run h R ⟨s,T,A,S⟩
  rw [hf,hg] at hr
  refine hr.mono le_rfl ?_
  simp only [Quad.size,flatten_length,slots_length,List.length_reverse,List.length_nil]
  omega

theorem reversePairs_run (R : Halve.Pairs) (m : ℕ) (s T A S : List ℝ) :
    let l := (slots R).length
    reversePairs.Runs ⟨(m:ℝ)::(l:ℝ)::s,flatten key3 (slots R) ++ T,A,S⟩
      ⟨(R.length:ℝ)::0::0::0::0::(m:ℝ)::(l:ℝ)::s,T,flatten key3 (slots R.reverse) ++ A,S⟩
      (reversePairs.size*(R.length+1))
      (30+12*R.length+s.length+T.length+A.length+S.length+reversePairs.size) := by
  let l : ℝ := (slots R).length
  let n : ℝ := R.length
  have hh : l/(1+1) = n := by
    dsimp only [l,n]
    rw [slots_length]
    push_cast
    ring
  have he : pairHeader.eval ⟨[m,l],[],[],[]⟩ =
      ((),⟨[n,n,0,0,0,0,m,l],[],[],[]⟩) := by
    change ((),(⟨[l/(1+1),l/(1+1),0,0,0,0,m,l],[],[],[]⟩ : Stacks)) = _
    rw [hh]
  have h₀ := Part.line_run pairHeader ⟨[m,l],[],[],[]⟩ _ ⟨s,flatten key3 (slots R) ++ T,A,S⟩
    ⟨rfl,rfl,rfl,rfl⟩ he
  have h₁ := movePair_run R (n::0::0::0::0::(m:ℝ)::l::s) T A S
  refine (h₀.join h₁).mono ?_ ?_
  · simp only [reversePairs,Part.seq,Nat.add_mul]
    rw [Nat.mul_succ (Part.line pairHeader).size]
    omega
  · simp only [reversePairs,Part.seq,max_le_iff,Quad.join,Quad.size,List.nil_append,
      List.length_append,List.length_cons,List.length_nil,flatten_length,slots_length]
    omega

def emitRecord : Rule Unit :=
  ⟨6,0,0,0,.send () ⟨[.add (.load 1) .one,.load 0],[],[],[.load 5,.load 4,.load 3,.load 2]⟩⟩

theorem emitRecord_run (u v w : ℝ) (m l : ℕ) (s T A S : List ℝ) :
    (Part.line emitRecord).Runs ⟨u::v::w::0::(m:ℝ)::(l:ℝ)::s,T,A,S⟩
      ⟨((m+1:ℕ):ℝ)::(l:ℝ)::s,T,A,u::v::w::0::S⟩
      (Part.line emitRecord).size (26+s.length+T.length+A.length+S.length+(Part.line emitRecord).size) := by
  have h := Part.line_run emitRecord ⟨[u,v,w,0,m,l],[],[],[]⟩
    ⟨[((m+1:ℕ):ℝ),l],[],[],[u,v,w,0]⟩ ⟨s,T,A,S⟩
    ⟨rfl,rfl,rfl,rfl⟩ (by rw [Nat.cast_add,Nat.cast_one]; rfl)
  refine h.mono le_rfl ?_
  simp only [Quad.join,Quad.size,List.length_append,List.length_cons,List.length_nil]
  omega

end
end Lumii.PlaneCut.Ram.Generator
