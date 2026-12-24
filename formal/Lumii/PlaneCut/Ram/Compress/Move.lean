import Lumii.PlaneCut.Ram.Pad

namespace Lumii.PlaneCut.Ram.Compress
noncomputable section
open Input Rewrite Rewrite.Quad Pad

private def parkHeader : Rule Unit :=
  ⟨2,0,0,0,.send () ⟨[.load 0,.one,.load 1,.load 0,.add (.add .one .one) .one,.load 0],
    [],[],[]⟩⟩

private def parkKey : Rule Unit :=
  ⟨1,3,0,0,.send () ⟨[.load 0],[],[.load 1,.load 2,.load 3],[]⟩⟩

def park : Part := (Part.line parkHeader).seq (Part.pass parkKey)

theorem park_run (X : List Key) (m : ℕ) (s L A S : List ℝ) :
    park.Runs ⟨(m:ℝ)::(X.length:ℝ)::s,flatten key3 X ++ L,A,S⟩
      ⟨1::(m:ℝ)::(X.length:ℝ)::(1+1+1)::(X.length:ℝ)::s,L,flatten key3 X.reverse ++ A,S⟩
      (park.size*(X.length+1))
      (30+6*X.length+s.length+L.length+A.length+S.length+park.size) := by
  let f : Key → Stacks := fun k => ⟨[],List.ofFn (key3 k),[],[]⟩
  let g : Key → Stacks := fun k => ⟨[],[],List.ofFn (key3 k),[]⟩
  have hm : Part.Moves parkKey f g := ⟨by intros; rfl,by intros; exact ⟨rfl,rfl,rfl,rfl⟩,
    by intros; rfl⟩
  have hn (Y : List Key) : Y.flatMap (fun _ => ([] : List ℝ)) = [] :=
    List.flatMap_eq_nil_iff.mpr (by simp)
  have hf : batch f X = ⟨[],flatten key3 X,[],[]⟩ := by simp only [f,batch,hn,flatten]
  have hg : batch g X.reverse = ⟨[],[],flatten key3 X.reverse,[]⟩ := by
    simp only [g,batch,hn,flatten]
  let tail : List ℝ := 1::(m:ℝ)::(X.length:ℝ)::(1+1+1)::(X.length:ℝ)::s
  have ha := Part.line_run parkHeader ⟨[m,X.length],[],[],[]⟩
    ⟨[X.length,1,m,X.length,1+1+1,X.length],[],[],[]⟩
    ⟨s,flatten key3 X ++ L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  have hb := Part.pass_run hm X ⟨tail,L,A,S⟩
  rw [hf,hg] at hb
  refine (ha.join hb).mono ?_ ?_
  · simp only [park,Part.seq,Nat.add_mul]
    rw [Nat.mul_succ (Part.line parkHeader).size]
    omega
  · simp only [park,Part.seq,tail,Quad.join,Quad.size,List.length_append,List.length_cons,
      List.length_nil,flatten_length,List.length_reverse,max_le_iff]
    omega

private def recoverHeader : Rule Unit :=
  ⟨1,0,0,0,.send () ⟨[.load 0,.add (.load 0) (.load 0)],[],[],[]⟩⟩

def recover : Part := (Part.line recoverHeader).seq (Part.pass (pour false))

theorem recover_run (X : List Key) (s L A S : List ℝ) :
    recover.Runs ⟨(X.length:ℝ)::s,L,flatten key3 X.reverse ++ A,S⟩
      ⟨((X.length+X.length:ℕ):ℝ)::s,flatten key3 X ++ L,A,S⟩
      (recover.size*(X.length+1))
      (30+6*X.length+s.length+L.length+A.length+S.length+recover.size) := by
  have ha := Part.line_run recoverHeader ⟨[X.length],[],[],[]⟩
    ⟨[X.length,((X.length+X.length:ℕ):ℝ)],[],[],[]⟩
    ⟨s,L,flatten key3 X.reverse ++ A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ (by rw [Nat.cast_add]; rfl)
  have hb := pour_run false X (((X.length+X.length:ℕ):ℝ)::s) L A S
  refine (ha.join hb).mono ?_ ?_
  · simp only [recover,Part.seq,Nat.add_mul]
    rw [Nat.mul_succ (Part.line recoverHeader).size]
    omega
  · simp only [recover,Part.seq,Quad.join,Quad.size,List.length_append,List.length_cons,
      List.length_nil,flatten_length,List.length_reverse,max_le_iff]
    omega

end
end Lumii.PlaneCut.Ram.Compress
