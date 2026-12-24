import Lumii.PlaneCut.Ram.Events.Order
import Lumii.PlaneCut.Ram.Dfs.ABI

/-!
Score a vertex by reversing the current block, then scoring each row
while returning it to its original tape. The query stays on the operand
stack as the first two words of the answer.
-/

namespace Lumii.PlaneCut.Ram.Events
noncomputable section
open Lumii.SphereChart Input Direct Rewrite

private def vertexHeader : Rule Unit :=
  ⟨9,0,0,0,.send () ⟨[.load 8,.load 1,.load 6,.load 5,.load 0],[],[],[]⟩⟩

private theorem vertex_header_run (k : ℕ) (x : Plane) (b : ℝ) (s L A S : List ℝ) :
    (Part.line vertexHeader).Runs
      ⟨(k:ℝ)::(List.ofFn (cutWords (.vertex x)) ++ (k:ℝ)::b::s),L,A,S⟩
      ⟨(k:ℝ)::(k:ℝ)::x 0::x 1::b::s,L,A,S⟩
      (Part.line vertexHeader).size (29+s.length+L.length+A.length+S.length+
        (Part.line vertexHeader).size) := by
  have h := Part.line_run vertexHeader
    ⟨(k:ℝ)::(List.ofFn (cutWords (.vertex x)) ++ [(k:ℝ),b]),[],[],[]⟩
    ⟨[k,k,x 0,x 1,b],[],[],[]⟩ ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  have hin : (List.ofFn (cutWords (.vertex x)) ++ [↑k,b]) ++ s =
      List.ofFn (cutWords (.vertex x)) ++ (k:ℝ)::b::s := List.append_assoc ..
  change (Part.line vertexHeader).Runs
    ⟨(k:ℝ)::((List.ofFn (cutWords (.vertex x)) ++ [(k:ℝ),b]) ++ s),L,A,S⟩
    ⟨(k:ℝ)::(k:ℝ)::x 0::x 1::b::s,L,A,S⟩ _ _ at h
  rw [hin] at h
  refine h.mono le_rfl ?_
  rw [Quad.join_size]
  simp only [Quad.size,List.length_append,List.length_cons,List.length_nil,List.length_ofFn]
  omega

private def vertexWires : Fin 7 → Expr 9 :=
  ![.load 4,.load 3,.load 2,.load 1,.load 0,.load 7,.load 6]

private def vertexRow : Rule Unit :=
  ⟨4,0,5,0,.send () ⟨[.load 8,.load 7,.load 6,.add (.load 5) (payExpr.plug vertexWires)],
    [],[],[.load 4,.load 3,.load 2,.load 1,.load 0]⟩⟩

private def vertexInput (n : ℕ) (x : Plane) (r : Row) (b : ℝ) : Stacks :=
  ⟨[n,x 0,x 1,b],[],List.ofFn (rowWords r),[]⟩

private theorem vertex_row_eval (n : ℕ) (x : Plane) (r : Row) (b : ℝ) :
    vertexRow.eval (vertexInput n x r b) =
      ((),⟨[n,x 0,x 1,b+r.pay x],[],[],List.ofFn (rowWords r)⟩) := by
  let v := (vertexInput n x r b).inputs 9
  have hv : (fun i => (vertexWires i).val v) = payInput r x := by
    funext j
    fin_cases j <;> rfl
  have hp : (payExpr.plug vertexWires).val v = r.pay x := by
    rw [Expr.val_plug,hv,Row.pay,pay,Expr.compute_eq]
  change ((), (⟨[n,x 0,x 1,b+(payExpr.plug vertexWires).val v],[],[],
    List.ofFn (rowWords r)⟩ : Stacks)) = _
  rw [hp]

private theorem vertex_row_run (n : ℕ) (x : Plane) (r : Row) (b : ℝ)
    (s L A S : List ℝ) :
    (Part.line vertexRow).Runs
      ⟨(n:ℝ)::x 0::x 1::b::s,L,List.ofFn (rowWords r) ++ A,S⟩
      ⟨(n:ℝ)::x 0::x 1::(b+r.pay x)::s,L,A,List.ofFn (rowWords r) ++ S⟩
      (Part.line vertexRow).size
      (29+s.length+L.length+A.length+S.length+(Part.line vertexRow).size) := by
  have h := Part.line_run vertexRow _ _ ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩
    (vertex_row_eval n x r b)
  refine h.mono le_rfl ?_
  rw [Quad.join_size]
  simp only [vertexInput,Quad.size,List.length_cons,List.length_nil,List.length_ofFn]
  omega

private def vertexScore := (Part.line vertexRow).times

private theorem vertex_score_run (X : List Row) (x : Plane) (b : ℝ) (s L A S : List ℝ) :
    vertexScore.Runs ⟨(X.length:ℝ)::x 0::x 1::b::s,L,flatten rowWords X ++ A,S⟩
      ⟨x 0::x 1::(b+(X.map fun r => r.pay x).sum)::s,L,A,flatten rowWords X.reverse ++ S⟩
      (vertexScore.size*(X.length+1))
      (29+5*X.length+s.length+L.length+A.length+S.length+vertexScore.size) := by
  have hsize : vertexScore.size = Part.countGate.size+(Part.line vertexRow).size := rfl
  induction X generalizing b S with
  | nil =>
    have h := Part.zero_times (Part.line vertexRow) ⟨x 0::x 1::b::s,L,A,S⟩
    simp only [List.reverse_nil,flatten,List.flatMap_nil,List.nil_append,List.map_nil,List.sum_nil,
      add_zero,List.length_nil,Nat.cast_zero,Nat.zero_add,Nat.mul_one]
    refine h.mono (by omega) ?_
    simp only [Quad.size,List.length_cons]
    omega
  | cons r X ih =>
    have ht := ih (b+r.pay x) (List.ofFn (rowWords r) ++ S)
    have hb := vertex_row_run X.length x r b s L (flatten rowWords X ++ A) S
    have hin : flatten rowWords (r::X) ++ A =
        List.ofFn (rowWords r) ++ (flatten rowWords X ++ A) := List.append_assoc ..
    have hout : flatten rowWords (r::X).reverse ++ S =
        flatten rowWords X.reverse ++ (List.ofFn (rowWords r) ++ S) := by
      simp only [List.reverse_cons,flatten,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.append_assoc]
    rw [hin,hout,List.length_cons,List.map_cons,List.sum_cons,← add_assoc]
    have step := Part.succ_times (p := Part.line vertexRow) X.length
      (x := ⟨x 0::x 1::b::s,L,List.ofFn (rowWords r) ++ (flatten rowWords X ++ A),S⟩)
      (y := ⟨x 0::x 1::(b+r.pay x)::s,L,flatten rowWords X ++ A,List.ofFn (rowWords r) ++ S⟩)
      hb ht
    refine step.mono ?_ ?_
    · rw [Nat.mul_succ vertexScore.size (X.length+1)]; omega
    · simp only [Quad.size,List.length_cons,List.length_append,List.length_ofFn,flatten_length,
        max_le_iff]
      omega

def vertex : Part := ((Part.line vertexHeader).seq (Part.pass reverseRows)).seq vertexScore

theorem vertex_run (D : Block) (x : Plane) (b : ℝ) (s L A S : List ℝ) :
    let k := D.data.length
    vertex.Runs ⟨(k:ℝ)::(List.ofFn (cutWords (.vertex x)) ++ (k:ℝ)::b::s),L,A,
      flatten rowWords D.data ++ S⟩
      ⟨Dfs.ans (D.search b (.vertex x)).answer ++ s,L,A,flatten rowWords D.data ++ S⟩
      (vertex.size*(k+1)) (40+12*k+s.length+L.length+A.length+S.length+vertex.size) := by
  have ha := vertex_header_run D.data.length x b s L A (flatten rowWords D.data ++ S)
  have hb := reverse_run D.data ((D.data.length:ℝ)::x 0::x 1::b::s) L A S
  have hc := vertex_score_run D.data.reverse x b s L A S
  rw [List.length_reverse,List.reverse_reverse,List.map_reverse,List.sum_reverse] at hc
  refine ((ha.join hb).join hc).mono ?_ ?_
  · simp only [vertex,Part.seq,Nat.add_mul]
    rw [Nat.mul_succ (Part.line vertexHeader).size]
    omega
  · simp only [vertex,Part.seq,List.length_append,List.length_cons,flatten_length,max_le_iff]
    omega

end
end Lumii.PlaneCut.Ram.Events
