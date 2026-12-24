import Lumii.PlaneCut.Ram.Events.Generate

/-! Restore the saved rows to the left stack in their original order. -/

namespace Lumii.PlaneCut.Ram.Boundary
noncomputable section
open Input Direct Rewrite

private def duplicateCount : Rule Unit :=
  ⟨2,0,0,0,.send () ⟨[.load 1,.load 1],[],[],[]⟩⟩

private def moveRow : Rule Unit :=
  ⟨1,0,5,0,.send () ⟨[.load 5],[.load 4,.load 3,.load 2,.load 1,.load 0],[],[]⟩⟩

def restore : Part :=
  ((Part.line duplicateCount).seq (Part.pass Events.reverseRows)).seq (Part.pass moveRow)

private theorem moveRow_run (X : List Row) (s L A S : List ℝ) :
    (Part.pass moveRow).Runs ⟨(X.length:ℝ)::s,L,flatten rowWords X ++ A,S⟩
      ⟨s,flatten rowWords X.reverse ++ L,A,S⟩
      ((Part.pass moveRow).size*(X.length+1))
      (21+10*X.length+s.length+L.length+A.length+S.length+(Part.pass moveRow).size) := by
  let f : Row → Stacks := fun r => ⟨[],[],List.ofFn (rowWords r),[]⟩
  let g : Row → Stacks := fun r => ⟨[],List.ofFn (rowWords r),[],[]⟩
  have h : Part.Moves moveRow f g := ⟨by intros; rfl,by intros; exact ⟨rfl,rfl,rfl,rfl⟩,
    by intros; rfl⟩
  have hn (Y : List Row) : Y.flatMap (fun _ => ([] : List ℝ)) = [] :=
    List.flatMap_eq_nil_iff.mpr (by simp)
  have hr := Part.pass_run h X ⟨s,L,A,S⟩
  have he : Quad.batch f X = ⟨[],[],flatten rowWords X,[]⟩ := by
    simp only [f,Quad.batch,hn,flatten]
  have hg : Quad.batch g X.reverse = ⟨[],flatten rowWords X.reverse,[],[]⟩ := by
    simp only [g,Quad.batch,hn,flatten]
  rw [he,hg] at hr
  refine hr.mono le_rfl ?_
  simp only [Quad.size,flatten_length,List.length_reverse,List.length_nil]
  omega

theorem restore_run (X : List Row) (b : ℝ) (s L A S : List ℝ) :
    restore.Runs ⟨(X.length:ℝ)::b::s,L,A,flatten rowWords X ++ S⟩
      ⟨s,flatten rowWords X ++ L,A,S⟩
      (restore.size*(X.length+1))
      (30+10*X.length+s.length+L.length+A.length+S.length+restore.size) := by
  have ha := Part.line_run duplicateCount ⟨[X.length,b],[],[],[]⟩ ⟨[X.length,X.length],[],[],[]⟩
    ⟨s,L,A,flatten rowWords X ++ S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  have hb := Events.reverse_run X ((X.length:ℝ)::s) L A S
  have hc := moveRow_run X.reverse s L A S
  simp only [List.reverse_reverse,List.length_reverse] at hc
  refine ((ha.join hb).join hc).mono ?_ ?_
  · simp only [restore,Part.seq,Nat.add_mul]
    rw [Nat.mul_succ (Part.line duplicateCount).size]
    omega
  · rw [Quad.join_size]
    simp only [restore,Part.seq,Quad.size,List.length_append,List.length_cons,
      List.length_nil,flatten_length,max_le_iff]
    omega

end
end Lumii.PlaneCut.Ram.Boundary
