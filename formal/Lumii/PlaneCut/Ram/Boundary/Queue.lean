import Lumii.PlaneCut.Ram.Boundary.Enqueue

/-!
Preserve the updated answer while decorating the reversed cell list
with the five DFS arguments. Even zero children emit one end tag.
-/

namespace Lumii.PlaneCut.Ram.Boundary
noncomputable section
open Input Direct Rewrite

def ticket (m k ρ n : ℕ) (d b : ℝ) (s : List ℝ) := (m:ℝ)::params k ρ n d b s

def beginQueue : Rule Unit :=
  ⟨9,0,0,0,.send () ⟨[.load 5,.load 4,.load 3,.load 2,.load 1,.load 0,
    .load 8,.load 7,.load 6],[],[],[.zero]⟩⟩

def endQueue : Rule Unit := ⟨5,0,0,0,.send () ⟨[],[],[],[]⟩⟩

def schedule := ((Part.line beginQueue).seq enqueue).seq (Part.line endQueue)

theorem schedule_run (U : List Cell) (k ρ n : ℕ) (d b : ℝ) (r : Answer) (s L A S : List ℝ) :
    schedule.Runs
      ⟨Dfs.ans r ++ ticket U.length k ρ n d b s,L,flatten cellWords U.reverse ++ A,S⟩
      ⟨Dfs.ans r ++ s,L,A,Dfs.queue k ρ n d b U S⟩ (schedule.size*(U.length+1))
      (43+16*U.length+s.length+L.length+A.length+S.length+schedule.size) := by
  have ha := Part.line_run beginQueue ⟨Dfs.ans r ++ ticket U.length k ρ n d b [],[],[],[]⟩
    ⟨ticket U.length k ρ n d b (Dfs.ans r),[],[],[0]⟩ ⟨s,L,flatten cellWords U.reverse ++ A,S⟩
    ⟨rfl,rfl,rfl,rfl⟩ rfl
  have hb := enqueue_run U.reverse [] k ρ n d b (Dfs.ans r ++ s) L A S
  simp only [List.reverse_reverse,List.length_reverse,List.length_nil,Nat.add_zero,
    List.append_nil] at hb
  have hc := Part.line_run endQueue ⟨params k ρ n d b [],[],[],[]⟩ ⟨[],[],[],[]⟩
    ⟨Dfs.ans r ++ s,L,A,Dfs.queue k ρ n d b U S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  refine ((ha.join hb).join hc).mono ?_ ?_
  · simp only [schedule,Part.seq,Nat.add_mul]
    rw [Nat.mul_succ (Part.line beginQueue).size,Nat.mul_succ (Part.line endQueue).size]
    omega
  · simp only [Quad.join,Quad.size,ticket,params,Dfs.ans,List.length_cons,List.length_nil,
      List.length_append,flatten_length,List.length_reverse,Dfs.queue_length,
      schedule,Part.seq,max_le_iff]
    omega

end
end Lumii.PlaneCut.Ram.Boundary
