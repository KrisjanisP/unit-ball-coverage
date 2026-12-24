import Lumii.PlaneCut.Ram.Part.Transfer
import Lumii.PlaneCut.Ram.Dfs.ABI

/-! Move the counted children from tape 1 onto the depth-first queue. -/

namespace Lumii.PlaneCut.Ram.Boundary
noncomputable section
open Input Direct Rewrite

def params (k ρ n : ℕ) (d b : ℝ) (s : List ℝ) :=
  (k:ℝ)::(ρ:ℝ)::(n:ℝ)::d::b::s

private def pushChild : Rule Unit :=
  ⟨6,0,10,0,.send () ⟨[.load 15,.load 14,.load 13,.load 12,.load 11,.load 10],[],[],
    [.one,.load 9,.load 8,.load 7,.load 6,.load 5,.load 4,.load 3,.load 2,.load 1,.load 0,
      .load 14,.load 13,.load 12,.load 11,.load 10]⟩⟩

def enqueue : Part := (Part.line pushChild).times

theorem enqueue_run (X U : List Cell) (k ρ n : ℕ) (d b : ℝ) (s L A S : List ℝ) :
    enqueue.Runs ⟨(X.length:ℝ)::params k ρ n d b s,L,flatten cellWords X ++ A,
      Dfs.queue k ρ n d b U S⟩
      ⟨params k ρ n d b s,L,A,Dfs.queue k ρ n d b (X.reverse ++ U) S⟩
      (enqueue.size*(X.length+1))
      (40+16*(X.length+U.length)+s.length+L.length+A.length+S.length+enqueue.size) := by
  have hsize : enqueue.size = Part.countGate.size+(Part.line pushChild).size := rfl
  induction X generalizing U with
  | nil =>
    have h := Part.zero_times (Part.line pushChild)
      ⟨params k ρ n d b s,L,A,Dfs.queue k ρ n d b U S⟩
    simp only [List.reverse_nil,flatten,List.flatMap_nil,List.nil_append,List.length_nil,
      Nat.zero_add,Nat.cast_zero,Nat.mul_one]
    refine h.mono (by omega) ?_
    simp only [Quad.size,params,List.length_cons,Dfs.queue_length]
    omega
  | cons c X ih =>
    let Q := Dfs.queue k ρ n d b U S
    let x : Stacks := ⟨params k ρ n d b s,L,List.ofFn (cellWords c) ++
      (flatten cellWords X ++ A),Q⟩
    let y : Stacks := ⟨params k ρ n d b s,L,flatten cellWords X ++ A,
      Dfs.queue k ρ n d b (c::U) S⟩
    have hb : (Part.line pushChild).Runs (Part.counted X.length x) (Part.counted X.length y)
        (Part.line pushChild).size (20+(Part.counted X.length x).size+(Part.line pushChild).size) := by
      exact Part.line_run pushChild
        ⟨(X.length:ℝ)::params k ρ n d b [],[],List.ofFn (cellWords c),[]⟩
        ⟨(X.length:ℝ)::params k ρ n d b [],[],[],
          1::(List.ofFn (cellWords c) ++ params k ρ n d b [])⟩
        ⟨s,L,flatten cellWords X ++ A,Q⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
    have hin : flatten cellWords (c::X) ++ A = List.ofFn (cellWords c) ++
        (flatten cellWords X ++ A) := List.append_assoc ..
    rw [hin,List.length_cons,List.reverse_cons,List.append_assoc X.reverse [c] U]
    refine (Part.succ_times X.length hb (ih (c::U))).mono ?_ ?_
    · rw [Nat.mul_succ enqueue.size (X.length+1)]
      omega
    · simp only [Part.counted,Quad.size,x,Q,params,Dfs.queue_length,List.length_cons,
        List.length_append,List.length_ofFn,flatten_length,max_le_iff]
      omega

end
end Lumii.PlaneCut.Ram.Boundary
