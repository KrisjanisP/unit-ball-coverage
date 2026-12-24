import Lumii.PlaneCut.Ram.Events.Generate
import Lumii.PlaneCut.Ram.TapeSort

/-!
Produce and sort a complete edge-event tape. The six-word records carry
the parameter and both weights. The heading count is the actual number
of records, including the zero-event case.
-/

namespace Lumii.PlaneCut.Ram.Events
noncomputable section
open Input Direct Rewrite TapeSort

def tag : Rule Unit := ⟨1,0,0,0,.send () ⟨[.load 0,.zero,.load 0],[],[],[]⟩⟩

private theorem tag_run (n : ℝ) (s L A S : List ℝ) :
    (Part.line tag).Runs ⟨n::s,L,A,S⟩ ⟨n::0::n::s,L,A,S⟩
      (Part.line tag).size (21+s.length+L.length+A.length+S.length+(Part.line tag).size) := by
  have h := Part.line_run tag ⟨[n],[],[],[]⟩ ⟨[n,0,n],[],[],[]⟩
    ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  refine h.mono le_rfl ?_
  simp only [Quad.join,Quad.size,List.length_append,List.length_cons,List.length_nil]; omega

def sorted (z : Segment) (X : List Row) := (Sort.run Sweep.timeLE (raw z X)).1

theorem sorted_length (z : Segment) (X : List Row) : (sorted z X).length = (raw z X).length := by
  rw [sorted,(Sort.run_spec ..).1,List.length_mergeSort]

def order := (produce.seq (Part.line tag)).seq (TapeSort.part eventCmp)
def factor := 40+82*order.size

private theorem cost {k m : ℕ} (hm : m ≤ 2*k) :
    produce.size*(k+1)+(Part.line tag).size+(TapeSort.part eventCmp).size*(bill m+1) ≤
      factor*((k+1)*(Nat.clog 2 k+1)) := by
  let t := (k+1)*(Nat.clog 2 k+1)
  have hl : Nat.clog 2 m ≤ Nat.clog 2 k+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ']
    exact hm.trans (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _))
  have ht : k+1 ≤ 82*t := by unfold t; nlinarith
  have hb : bill m+1 ≤ 82*t := by
    have hh := Nat.mul_le_mul hm (Nat.add_le_add_right hl 1)
    unfold bill t; nlinarith
  refine le_trans (b := order.size*(82*t)) ?_ ?_
  · simp only [order,Part.seq,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ ht)
      (Nat.le_mul_of_pos_right _ (by omega))) (Nat.mul_le_mul_left _ hb)
  · rw [← Nat.mul_assoc,Nat.mul_comm order.size]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem order_run (z : Segment) (X : List Row) (s L A S : List ℝ) :
    let R := sorted z X
    let k := X.length
    order.Runs ⟨(k:ℝ)::(cut z ++ s),L,A,flatten rowWords X ++ S⟩
      ⟨(R.length:ℝ)::(cut z ++ s),flatten event6 R ++ L,A,flatten rowWords X ++ S⟩
      (factor*((k+1)*(Nat.clog 2 k+1))) (factor*(k+1)+s.length+L.length+A.length+S.length) := by
  let E := raw z X
  let B := flatten rowWords X ++ S
  have ha := produce_run z X s L A S
  have hb := tag_run E.length (cut z ++ s) (flatten event6 E ++ L) A B
  have hc := events_run E ((E.length:ℝ)::(cut z ++ s)) L A B
  dsimp only
  rw [sorted_length]
  refine ((ha.join hb).join hc).mono (cost (raw_bound z X)) ?_
  have ht := raw_bound z X
  rw [factor,Nat.add_mul 40,Nat.mul_succ (82*order.size)]
  simp only [E,B,cut,order,Part.seq,List.length_append,List.length_cons,List.length_ofFn,
    flatten_length,max_le_iff]
  omega

end
end Lumii.PlaneCut.Ram.Events
