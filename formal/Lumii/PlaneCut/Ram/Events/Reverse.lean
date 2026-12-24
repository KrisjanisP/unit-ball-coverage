import Lumii.PlaneCut.Ram.Events.Buckets

/-! Reverse the event tape and install the terminal group header. -/

namespace Lumii.PlaneCut.Ram.Events
noncomputable section
open Input Direct Sweep Rewrite TapeSort

private def duplicateCount : Rule Unit :=
  ⟨1,0,0,0,.send () ⟨[.load 0,.load 0],[],[],[]⟩⟩

private def moveEvent : Rule Unit :=
  ⟨1,6,0,0,.send () ⟨[.load 0],[],[.load 1,.load 2,.load 3,.load 4,.load 5,.load 6],[]⟩⟩

private def terminal : Rule Unit :=
  ⟨7,0,0,0,.send () ⟨[.load 6,.load 5,.load 4,.load 3,.load 2,.load 1,.load 0],
    [.zero,.load 0,.load 0],[],[]⟩⟩

def turn : Part :=
  ((Part.line duplicateCount).seq (Part.pass moveEvent)).seq (Part.line terminal)

private theorem moveEvent_run (X : List (ℝ × Row)) (s L A S : List ℝ) :
    (Part.pass moveEvent).Runs ⟨(X.length:ℝ)::s,flatten event6 X ++ L,A,S⟩
      ⟨s,L,flatten event6 X.reverse ++ A,S⟩
      ((Part.pass moveEvent).size*(X.length+1))
      (21+12*X.length+s.length+L.length+A.length+S.length+(Part.pass moveEvent).size) := by
  let f : ℝ × Row → Stacks := fun r => ⟨[],List.ofFn (event6 r),[],[]⟩
  let g : ℝ × Row → Stacks := fun r => ⟨[],[],List.ofFn (event6 r),[]⟩
  have h : Part.Moves moveEvent f g := ⟨by intros; rfl,by intros; exact ⟨rfl,rfl,rfl,rfl⟩,
    by intros; rfl⟩
  have hn (Y : List (ℝ × Row)) : Y.flatMap (fun _ => ([] : List ℝ)) = [] :=
    List.flatMap_eq_nil_iff.mpr (by simp)
  have hr := Part.pass_run h X ⟨s,L,A,S⟩
  have he : Quad.batch f X = ⟨[],flatten event6 X,[],[]⟩ := by
    simp only [f,Quad.batch,hn,flatten]
  have hg : Quad.batch g X.reverse = ⟨[],[],flatten event6 X.reverse,[]⟩ := by
    simp only [g,Quad.batch,hn,flatten]
  rw [he,hg] at hr
  refine hr.mono le_rfl ?_
  simp only [Quad.size,flatten_length,List.length_reverse,List.length_nil]
  omega

private theorem terminal_eval (k : ℝ) (z : Segment) :
    terminal.eval ⟨k::cut z,[],[],[]⟩ =
      ((),⟨k::cut z,[0,z.hi,z.hi],[],[]⟩) := by
  have h : terminal.eval ⟨k::cut z,[],[],[]⟩ =
      ((),⟨k::cut z,[0,cutWords (.edge z) 5,cutWords (.edge z) 5],[],[]⟩) := rfl
  simpa only [hi_eq] using h

theorem turn_run (z : Segment) (X : List (ℝ × Row)) (s L A S : List ℝ) :
    turn.Runs ⟨(X.length:ℝ)::(cut z ++ s),flatten event6 X ++ L,A,S⟩
      ⟨(X.length:ℝ)::(cut z ++ s),[0,z.hi,z.hi] ++ L,flatten event6 X.reverse ++ A,S⟩
      (turn.size*(X.length+1))
      (30+12*X.length+s.length+L.length+A.length+S.length+turn.size) := by
  have ha := Part.line_run duplicateCount ⟨[X.length],[],[],[]⟩ ⟨[X.length,X.length],[],[],[]⟩
    ⟨cut z ++ s,flatten event6 X ++ L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  have hb := moveEvent_run X ((X.length:ℝ)::(cut z ++ s)) L A S
  have hc := Part.line_run terminal _ _ ⟨s,L,flatten event6 X.reverse ++ A,S⟩
    ⟨rfl,rfl,rfl,rfl⟩ (terminal_eval X.length z)
  refine ((ha.join hb).join hc).mono ?_ ?_
  · simp only [turn,Part.seq,Nat.add_mul]
    rw [Nat.mul_succ (Part.line duplicateCount).size,Nat.mul_succ (Part.line terminal).size]
    omega
  · rw [Quad.join_size,Quad.join_size]
    simp only [turn,Part.seq,Quad.size,List.length_append,List.length_cons,
      List.length_nil,flatten_length,cut_length,List.length_reverse,max_le_iff]
    omega

end
end Lumii.PlaneCut.Ram.Events
