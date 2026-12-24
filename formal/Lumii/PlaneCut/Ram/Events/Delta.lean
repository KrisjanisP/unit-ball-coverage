import Lumii.PlaneCut.Ram.Events.Gate

/-! Consume one grouped row at a time, carrying both score adjustments. -/

namespace Lumii.PlaneCut.Ram.Events
noncomputable section
open Input Direct Sweep Rewrite

private def deltaWires (i : Fin 17) : Fin 12 → Expr 17 :=
  ![.load 5,.load 4,.load 3,.load 2,.load 1,.load 0,.load i,
    .load 12,.load 13,.load 14,.load 15,.load 16]

private def deltaPay (i : Fin 17) : Expr 17 := payAt.plug (deltaWires i)

private def update : Rule Unit :=
  ⟨12,5,0,0,.send () ⟨[.load 11,.load 10,.load 9,.load 8,
    .add (.load 7) (.sub (deltaPay 9) (deltaPay 10)),
    .add (.load 6) (.sub (deltaPay 8) (deltaPay 10)),
    .load 5,.load 4,.load 3,.load 2,.load 1,.load 0],[],[],[]⟩⟩

def delta : Part := (Part.line update).times

private def deltaData (z : Segment) (n : ℕ) (x t y a b : ℝ) : List ℝ :=
  (n:ℝ)::x::t::y::a::b::cut z

private theorem deltaPay_val (z : Segment) (n : ℕ) (x t y a b : ℝ) (q : Row)
    (i : Fin 17) (u : ℝ)
    (h : (⟨deltaData z n x t y a b,List.ofFn (rowWords q),[],[]⟩ : Stacks).inputs 17 i = u) :
    (deltaPay i).val ((⟨deltaData z n x t y a b,List.ofFn (rowWords q),[],[]⟩ : Stacks).inputs 17) =
      fee z q u := by
  rw [deltaPay,Expr.val_plug,fee,Row.pay,← payAt_eq]
  apply congrArg payAt.val
  funext j
  fin_cases j <;> first | rfl | exact h

private theorem update_eval (z : Segment) (n : ℕ) (x t y a b : ℝ) (q : Row) :
    update.eval ⟨deltaData z n x t y a b,List.ofFn (rowWords q),[],[]⟩ =
      ((),⟨deltaData z n x t y (a+(fee z q t-fee z q x)) (b+(fee z q y-fee z q x)),
        [],[],[]⟩) := by
  let v := (⟨deltaData z n x t y a b,List.ofFn (rowWords q),[],[]⟩ : Stacks).inputs 17
  change ((),(⟨deltaData z n x t y (a+((deltaPay 9).val v-(deltaPay 10).val v))
      (b+((deltaPay 8).val v-(deltaPay 10).val v)),[],[],[]⟩ : Stacks)) = _
  rw [deltaPay_val z n x t y a b q 9 t rfl,deltaPay_val z n x t y a b q 8 y rfl,
    deltaPay_val z n x t y a b q 10 x rfl]

private theorem update_run (z : Segment) (n : ℕ) (x t y a b : ℝ) (q : Row)
    (r : ℝ × ℝ) (s L A S : List ℝ) :
    (Part.line update).Runs
      (Part.counted n ⟨work z x t y a b r s,List.ofFn (rowWords q) ++ L,A,S⟩)
      (Part.counted n ⟨work z x t y (a+(fee z q t-fee z q x)) (b+(fee z q y-fee z q x)) r s,
        L,A,S⟩)
      (Part.line update).size (39+s.length+L.length+A.length+S.length+(Part.line update).size) := by
  have h := Part.line_run update _ _ ⟨r.1::r.2::s,L,A,S⟩
    ⟨rfl,rfl,rfl,rfl⟩ (update_eval z n x t y a b q)
  refine h.mono le_rfl ?_
  rw [Quad.join_size]
  simp only [Quad.size,deltaData,List.length_cons,List.length_ofFn,cut_length,List.length_nil]
  omega

private theorem adjustStream_cons (f : Row → ℝ → ℝ) (q : Row) (X : List Row)
    (x t a : ℝ) :
    adjustStream f (q::X) x t a = adjustStream f X x t (a+(f q t-f q x)) := by
  simp only [adjustStream,List.map_cons,List.sum_cons,add_assoc]

theorem delta_run (z : Segment) (X : List Row) (x t y a b : ℝ) (r : ℝ × ℝ)
    (s L A S : List ℝ) :
    delta.Runs ⟨(X.length:ℝ)::work z x t y a b r s,flatten rowWords X ++ L,A,S⟩
      ⟨work z x t y (adjustStream (fee z) X x t a) (adjustStream (fee z) X x y b) r s,L,A,S⟩
      (delta.size*(X.length+1))
      (34+5*X.length+s.length+L.length+A.length+S.length+delta.size) := by
  have hg : delta.size = Part.countGate.size+(Part.line update).size := rfl
  induction X generalizing a b with
  | nil =>
    have h := Part.zero_times (Part.line update) ⟨work z x t y a b r s,L,A,S⟩
    simp only [List.length_nil,Nat.cast_zero,flatten,List.flatMap_nil,List.nil_append,
      adjustStream,List.map_nil,List.sum_nil,add_zero,Nat.mul_zero]
    refine h.mono (by omega) ?_
    simp only [Quad.size,work,List.length_cons,List.length_append,cut_length]
    omega
  | cons q X ih =>
    have hin : flatten rowWords (q::X) ++ L =
        List.ofFn (rowWords q) ++ (flatten rowWords X ++ L) := List.append_assoc ..
    rw [hin,List.length_cons,adjustStream_cons,adjustStream_cons]
    have hb := update_run z X.length x t y a b q r s (flatten rowWords X ++ L) A S
    have ht := ih (a+(fee z q t-fee z q x)) (b+(fee z q y-fee z q x))
    have step := Part.succ_times X.length hb ht
    refine step.mono ?_ ?_
    · rw [Nat.mul_succ delta.size (X.length+1)]
      omega
    · simp only [max_le_iff,Quad.size,work,List.length_cons,List.length_append,cut_length,
        List.length_ofFn,flatten_length]
      omega

end
end Lumii.PlaneCut.Ram.Events
