import Lumii.PlaneCut.Ram.Pad.Copy
import Lumii.PlaneCut.Ram.Pad.Count
import Lumii.PlaneCut.Ram.TapeSort

/-!
The first unbounded part of a genuine split. Count physical rows, sort
their keys and append the required prefix. The original weighted rows
end above the suspended caller on tape 2, in the original order.
-/

namespace Lumii.PlaneCut.Ram.Pad
noncomputable section
open Input Rewrite

def saveCount : Rule Unit :=
  ⟨1,0,0,0,.send () ⟨[.load 0,.load 0,.zero,.load 0],[],[],[]⟩⟩

private theorem save_run (k : ℝ) (s L A S : List ℝ) :
    (Part.line saveCount).Runs ⟨k::s,L,A,S⟩ ⟨k::k::0::k::s,L,A,S⟩
      (Part.line saveCount).size (21+s.length+L.length+A.length+S.length+(Part.line saveCount).size) := by
  have h := Part.line_run saveCount ⟨[k],[],[],[]⟩ ⟨[k,k,0,k],[],[],[]⟩
    ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  refine h.mono le_rfl ?_
  simp only [Quad.join,Quad.size,List.length_append,List.length_cons,List.length_nil]; omega

def prepare := (count.seq (Part.line saveCount)).seq (Part.pass project)

theorem prepare_run (X : List Row) (s A S : List ℝ) :
    let k := X.length
    prepare.Runs ⟨s,flatten rowWords X,A,S⟩
      ⟨(k:ℝ)::0::(k:ℝ)::s,flatten TapeSort.key6 (X.map Row.key),A,flatten rowWords X ++ S⟩
      (prepare.size*(k+1)) (36+16*k+s.length+A.length+S.length+prepare.size) := by
  have h₀ := count_run X s A S
  have h₁ := save_run X.length s [] ((flatten rowWords X).reverse ++ A) S
  have h₂ := project_run X ((X.length:ℝ)::0::(X.length:ℝ)::s) [] A S
  rw [List.append_nil] at h₂
  refine ((h₀.join h₁).join h₂).mono ?_ ?_
  · simp only [prepare,Part.seq,Nat.add_mul,show count.size = 14 from rfl]
    rw [Nat.mul_succ (Part.line saveCount).size]; omega
  · simp only [prepare,Part.seq,List.length_nil,List.length_cons,List.length_reverse,
      List.length_append,flatten_length,max_le_iff]
    omega

def part := (prepare.seq (TapeSort.part TapeSort.keyCmp)).seq extend

def factor := 36+20*part.size

private theorem time_bound (k : ℕ) :
    prepare.size*(k+1)+(TapeSort.part TapeSort.keyCmp).size*(TapeSort.bill k+1)+
      (power.size*(Nat.clog 2 k+2)+copy.size*(k+1)) ≤
      factor*((k+1)*(Nat.clog 2 k+1)) := by
  let t := (k+1)*(Nat.clog 2 k+1)
  have ha : k+1 ≤ 20*t := by unfold t; nlinarith
  have hb : TapeSort.bill k+1 ≤ 20*t := by unfold TapeSort.bill t; nlinarith
  have hc : Nat.clog 2 k+2 ≤ 20*t := by unfold t; nlinarith
  refine le_trans (b := part.size*(20*t)) ?_ ?_
  · simp only [part,extend,Part.seq,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hb))
      (Nat.add_le_add (Nat.mul_le_mul_left _ hc) (Nat.mul_le_mul_left _ ha))
  · rw [← Nat.mul_assoc,Nat.mul_comm part.size]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem run (D : Block) (hk : 0 < D.data.length) (s A S : List ℝ) :
    let k := D.data.length
    let h := Nat.clog 2 k
    part.Runs ⟨s,flatten rowWords D.data,A,S⟩
      ⟨(h:ℝ)::((2^h:ℕ):ℝ)::(k:ℝ)::s,flatten key3 D.padSorted.1,A,flatten rowWords D.data ++ S⟩
      (factor*((k+1)*(h+1))) (factor*(k+1)+s.length+A.length+S.length) := by
  have ha := prepare_run D.data s A S
  let B := flatten rowWords D.data ++ S
  have hb := TapeSort.keys_run D ((D.data.length:ℝ)::s) [] A B
  simp only [List.append_nil] at hb
  have hc := extend_run D hk s [] A B
  simp only [List.append_nil] at hc
  refine ((ha.join hb).join hc).mono (time_bound _) ?_
  rw [factor,Nat.add_mul,Nat.mul_succ (20*part.size)]
  simp only [part,Part.seq,B,List.length_cons,List.length_append,flatten_length,List.length_nil,
    max_le_iff]
  omega

end
end Lumii.PlaneCut.Ram.Pad
