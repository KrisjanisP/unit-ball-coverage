import Lumii.PlaneCut.Ram.Boundary.Loop
import Lumii.PlaneCut.Ram.Events.Edge
import Lumii.PlaneCut.Ram.Events.Vertex

/-! One instruction-level cut search, including dispatch and comparison. -/

namespace Lumii.PlaneCut.Ram.Boundary
noncomputable section
open Input Direct Rewrite Events

def search := Part.choose dispatch vertex edge
def step := search.seq (Part.line select)
def localCost := 40+vertex.size+edgeFactor
def stepCost := 40+dispatch.size+localCost+(Part.line select).size

private theorem run_one (D : Block) (f : Cut) (b : ℝ) (s L A S : List ℝ) :
    let k := D.data.length
    (if isVertex f then vertex else edge).Runs
      ⟨operands k b f s,L,A,flatten rowWords D.data ++ S⟩
      ⟨Dfs.ans (D.search b f).answer ++ s,L,A,flatten rowWords D.data ++ S⟩
      (localCost*rate k) (localCost*(k+1)+s.length+L.length+A.length+S.length) := by
  have hv : vertex.size ≤ localCost := by unfold localCost; omega
  have he : edgeFactor ≤ localCost := Nat.le_add_left _ _
  cases f with
  | vertex x =>
    refine (vertex_run D x b s L A S).mono (Nat.mul_le_mul hv (floor _)) ?_
    rw [localCost,Nat.add_mul (40+_),Nat.add_mul 40,Nat.mul_succ vertex.size]
    omega
  | edge z =>
    refine (edge_run D z b s L A S).mono (Nat.mul_le_mul_right _ he) ?_
    have := Nat.mul_le_mul_right (D.data.length+1) he
    omega

theorem step_run : Handles step stepCost := by
  intro D f n b r s L A S
  let k := D.data.length
  let W := flatten rowWords D.data ++ S
  have h := run_one D f b (frame n k b r s) L A S
  have hd := Part.choose_run (p := vertex) (q := edge)
    (s := ⟨Dfs.ans r ++ s,L,A,W⟩)
    ⟨rfl,rfl,rfl,rfl⟩ (dispatch_eval n k b f) h
  have hs := select_run n k b r (D.search b f).answer s L A W
  refine (hd.join hs).mono ?_ ?_
  · have hp : 0 < rate D.data.length := lt_of_lt_of_le (by omega) (floor _)
    have ha := Nat.le_mul_of_pos_right dispatch.size hp
    have hb := Nat.le_mul_of_pos_right (Part.line select).size hp
    rw [stepCost,Nat.add_mul (_+localCost),Nat.add_mul (40+_),Nat.add_mul 40]
    omega
  · rw [Quad.join_size]
    have ha := Nat.le_mul_of_pos_right dispatch.size (Nat.succ_pos D.data.length)
    have hb := Nat.le_mul_of_pos_right (Part.line select).size (Nat.succ_pos D.data.length)
    simp only [call,Quad.size,Dfs.ans,W,frame,List.length_cons,List.length_append,
      List.length_ofFn,List.length_nil,flatten_length,max_le_iff]
    rw [stepCost]
    simp only [Nat.add_mul,Nat.succ_eq_add_one] at *
    omega

def foldCost := stepCost+Part.countGate.size+30

theorem fold_run (D : Block) (F : List Cut) (b : ℝ) (r : Answer) (s L A S : List ℝ) :
    let k := D.data.length
    step.times.Runs ⟨frame F.length k b r s,flatten cutWords F ++ L,A,flatten rowWords D.data ++ S⟩
      ⟨current k b (D.boundary b F r).answer s,L,A,flatten rowWords D.data ++ S⟩
      (foldCost*((F.length+1)*rate k))
      (foldCost*((F.length+1)*(k+1))+s.length+L.length+A.length+S.length) :=
  repeat_run step_run D F b r s L A S

end
end Lumii.PlaneCut.Ram.Boundary
