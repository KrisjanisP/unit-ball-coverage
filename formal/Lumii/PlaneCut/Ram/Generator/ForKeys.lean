import Lumii.PlaneCut.Ram.Pad

namespace Lumii.PlaneCut.Ram.Generator
noncomputable section
open Input Rewrite Pad

private def duplicateHeader : Rule Unit :=
  ⟨2,0,0,0,.send () ⟨[.load 0,.load 0,.load 0,.load 1,.load 0],[],[],[]⟩⟩

private def toAux : Rule Unit :=
  ⟨1,3,0,0,.send () ⟨[.load 0],[],[],[.load 1,.load 2,.load 3]⟩⟩

private def fromAux : Rule Unit :=
  let key : List (Expr 4) := [.load 2,.load 1,.load 0]
  ⟨1,0,0,3,.send () ⟨[.load 3],key,key,[]⟩⟩

def duplicate : Part :=
  ((Part.line duplicateHeader).seq (Part.pass toAux)).seq (Part.pass fromAux)

private theorem flat_empty {α : Type} (L : List α) :
    L.flatMap (fun _ => ([] : List ℝ)) = [] := List.flatMap_eq_nil_iff.mpr (by simp)

private theorem toAux_run (L : List Key) (s T A S : List ℝ) :
    let p := Part.pass toAux
    p.Runs ⟨(L.length:ℝ)::s,flatten key3 L ++ T,A,S⟩
      ⟨s,T,A,flatten key3 L.reverse ++ S⟩
      (p.size*(L.length+1))
      (21+6*L.length+s.length+T.length+A.length+S.length+p.size) := by
  let f : Key → Stacks := fun k => ⟨[],List.ofFn (key3 k),[],[]⟩
  let g : Key → Stacks := fun k => ⟨[],[],[],List.ofFn (key3 k)⟩
  have h : Part.Moves toAux f g :=
    ⟨by intros; rfl,by intros; exact ⟨rfl,rfl,rfl,rfl⟩,by intros; rfl⟩
  have he : Quad.batch f L = ⟨[],flatten key3 L,[],[]⟩ := by
    simp only [f,Quad.batch,flat_empty,flatten]
  have ht : Quad.batch g L.reverse = ⟨[],[],[],flatten key3 L.reverse⟩ := by
    simp only [g,Quad.batch,flat_empty,flatten]
  have hr := Part.pass_run h L ⟨s,T,A,S⟩
  rw [he,ht] at hr
  refine hr.mono le_rfl ?_
  simp only [Quad.size,flatten_length,List.length_reverse,List.length_nil]
  omega

private theorem fromAux_run (L : List Key) (s T A S : List ℝ) :
    let p := Part.pass fromAux
    p.Runs ⟨(L.length:ℝ)::s,T,A,flatten key3 L.reverse ++ S⟩
      ⟨s,flatten key3 L ++ T,flatten key3 L ++ A,S⟩
      (p.size*(L.length+1))
      (21+9*L.length+s.length+T.length+A.length+S.length+p.size) := by
  let f : Key → Stacks := fun k => ⟨[],[],[],List.ofFn (key3 k)⟩
  let g : Key → Stacks := fun k => ⟨[],List.ofFn (key3 k),List.ofFn (key3 k),[]⟩
  have h : Part.Moves fromAux f g :=
    ⟨by intros; rfl,by intros; exact ⟨rfl,rfl,rfl,rfl⟩,by intros; rfl⟩
  have he : Quad.batch f L.reverse = ⟨[],[],[],flatten key3 L.reverse⟩ := by
    simp only [f,Quad.batch,flat_empty,flatten]
  have ht : Quad.batch g L = ⟨[],flatten key3 L,flatten key3 L,[]⟩ := by
    simp only [g,Quad.batch,flat_empty,flatten]
  have hr := Part.pass_run h L.reverse ⟨s,T,A,S⟩
  rw [List.reverse_reverse,List.length_reverse,he,ht] at hr
  refine hr.mono le_rfl ?_
  simp only [Quad.size,flatten_length,List.length_reverse,List.length_nil]
  omega

theorem duplicate_run (L : List Key) (m : ℕ) (s T A S : List ℝ) :
    duplicate.Runs ⟨(m:ℝ)::(L.length:ℝ)::s,flatten key3 L ++ T,A,S⟩
      ⟨(L.length:ℝ)::(m:ℝ)::(L.length:ℝ)::s,flatten key3 L ++ T,flatten key3 L ++ A,S⟩
      (duplicate.size*(L.length+1))
      (30+12*L.length+s.length+T.length+A.length+S.length+duplicate.size) := by
  let n : ℝ := L.length
  have h₀ := Part.line_run duplicateHeader ⟨[m,n],[],[],[]⟩ ⟨[n,n,n,m,n],[],[],[]⟩
    ⟨s,flatten key3 L ++ T,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  have h₁ := toAux_run L (n::n::(m:ℝ)::n::s) T A S
  have h₂ := fromAux_run L (n::(m:ℝ)::n::s) T A S
  refine ((h₀.join h₁).join h₂).mono ?_ ?_
  · simp only [duplicate,Part.seq,Nat.add_mul]
    rw [Nat.mul_succ (Part.line duplicateHeader).size]
    omega
  · simp only [duplicate,Part.seq,max_le_iff,Quad.join,Quad.size,List.nil_append,
      List.length_append,List.length_cons,List.length_nil,flatten_length]
    omega

def enter : Rule Unit :=
  ⟨3,0,3,0,.send () ⟨[.load 4,.load 3,.load 2,.load 1,.load 0],[],[.load 5],[]⟩⟩

def leave : Rule Unit :=
  ⟨5,0,1,0,.send () ⟨[.load 0,.load 5,.load 4],[],[],[]⟩⟩

theorem enter_run (i m l : ℕ) (k : Key) (s T A S : List ℝ) :
    (Part.line enter).Runs ⟨(i:ℝ)::(m:ℝ)::(l:ℝ)::s,T,List.ofFn (key3 k) ++ A,S⟩
      ⟨(m:ℝ)::(l:ℝ)::(List.ofFn (key3 k) ++ s),T,(i:ℝ)::A,S⟩
      (Part.line enter).size (26+s.length+T.length+A.length+S.length+(Part.line enter).size) := by
  have h := Part.line_run enter ⟨[i,m,l],[],List.ofFn (key3 k),[]⟩
    ⟨(m:ℝ)::(l:ℝ)::List.ofFn (key3 k),[],[i],[]⟩ ⟨s,T,A,S⟩
    ⟨rfl,rfl,rfl,rfl⟩ rfl
  refine h.mono le_rfl ?_
  simp only [Quad.join,Quad.size,List.length_append,List.length_cons,List.length_nil,List.length_ofFn]
  omega

theorem leave_run (i m l : ℕ) (k : Key) (s T A S : List ℝ) :
    (Part.line leave).Runs ⟨(m:ℝ)::(l:ℝ)::(List.ofFn (key3 k) ++ s),T,(i:ℝ)::A,S⟩
      ⟨(i:ℝ)::(m:ℝ)::(l:ℝ)::s,T,A,S⟩
      (Part.line leave).size (26+s.length+T.length+A.length+S.length+(Part.line leave).size) := by
  have h := Part.line_run leave ⟨(m:ℝ)::(l:ℝ)::List.ofFn (key3 k),[],[i],[]⟩
    ⟨[i,m,l],[],[],[]⟩ ⟨s,T,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  refine h.mono le_rfl ?_
  simp only [Quad.join,Quad.size,List.length_append,List.length_cons,List.length_nil,List.length_ofFn]
  omega

end
end Lumii.PlaneCut.Ram.Generator
