import Lumii.PlaneCut.Ram.Fast.Base

/-! A counted pass folds consecutive equal keys, preserving the order
of the groups after a second, reversing pass. -/

namespace Lumii.PlaneCut.Ram.Fast
noncomputable section
open Input Rewrite Rewrite.Quad
open scoped Classical

private def dummy : List ℝ := [0,0,0,0,0]

private def dummyRow : Row := ⟨(0,0),0,0⟩

private def install : Rule Unit :=
  ⟨0,0,0,0,.send () ⟨[],[],[.zero,.zero,.zero,.zero,.zero],[]⟩⟩

private def sameWord (a b : Expr 13) : Expr 13 :=
  .both (.weak a b) (.weak b a)

private def sameHead : Expr 13 :=
  .both (.strict .zero (.load 5))
    (.both (sameWord (.load 7) (.load 4))
      (.both (sameWord (.load 8) (.load 3)) (sameWord (.load 9) (.load 2))))

private def collapseStep : Rule Unit :=
  let head : List (Expr 13) := [.load 4,.load 3,.load 2,.load 1,.load 0]
  let row : List (Expr 13) := [.load 7,.load 8,.load 9,.load 10,.load 11]
  ⟨2,6,5,0,.test sameHead
    (.send () ⟨[.load 6,.load 5],[],
      [.load 4,.load 3,.load 2,.add (.load 10) (.load 1),.add (.load 11) (.load 0)],[]⟩)
    (.send () ⟨[.load 6,.add (.load 5) .one],[],row ++ head,[]⟩)⟩

private def reverseStep : Rule Unit :=
  ⟨1,0,5,0,.send () ⟨[.load 5],[.load 4,.load 3,.load 2,.load 1,.load 0],[],[]⟩⟩

private def cleanup : Rule Unit :=
  ⟨0,0,5,0,.send () ⟨[],[],[],[]⟩⟩

private def stepPrefix (n k : ℕ) (r s : Row) : Stacks :=
  ⟨[(n:ℝ),(k:ℝ)],List.ofFn (pack r),List.ofFn (rowWords s),[]⟩

private theorem sameHead_eval (n k : ℕ) (r s : Row) :
    sameHead.yes ((stepPrefix n k r s).inputs 13) ↔ 0 < k ∧ r.key = s.key := by
  simp only [sameHead,sameWord,Expr.yes_both,Expr.yes_weak,Expr.yes_strict,Expr.val]
  change (0 < (k:ℝ)) ∧
    ((r.key.1 0 ≤ s.key.1 0 ∧ s.key.1 0 ≤ r.key.1 0) ∧
      ((r.key.1 1 ≤ s.key.1 1 ∧ s.key.1 1 ≤ r.key.1 1) ∧
        (r.key.2 ≤ s.key.2 ∧ s.key.2 ≤ r.key.2))) ↔ _
  simp only [Nat.cast_pos,← le_antisymm_iff,Prod.ext_iff,Direct.plane_eq_iff,and_assoc]

private theorem collapseStep_eval (n k : ℕ) (r s : Row) :
    collapseStep.eval (stepPrefix n k r s) =
      ((), if 0 < k ∧ r.key = s.key then
        ⟨[(n:ℝ),(k:ℝ)],[],List.ofFn (rowWords (s.accumulate r)),[]⟩
      else
        ⟨[(n:ℝ),((k+1:ℕ):ℝ)],[],List.ofFn (rowWords r) ++ List.ofFn (rowWords s),[]⟩) := by
  change (if sameHead.yes ((stepPrefix n k r s).inputs 13) then _ else _) = _
  rw [sameHead_eval]
  by_cases h : 0 < k ∧ r.key = s.key
  · rw [ite_eq_left h,ite_eq_left h]
    rfl
  · rw [ite_eq_right h,ite_eq_right h,Nat.cast_succ]
    rfl

private def state (X B : List Row) : Stacks :=
  ⟨[(B.length:ℝ)],flatten pack X,flatten rowWords B ++ dummy,[]⟩

private theorem push_run (n : ℕ) (r : Row) (X B : List Row) :
    (Part.line collapseStep).Runs
      (Part.counted n (state (r::X) B)) (Part.counted n (state X (push B r)))
      (Part.line collapseStep).size
      (20+(Part.counted n (state (r::X) B)).size+(Part.line collapseStep).size) := by
  have localRun (k : ℕ) (s : Row) (T : List ℝ) :=
    Part.line_run collapseStep (stepPrefix n k r s) _
      ⟨[],flatten pack X,T,[]⟩ ⟨rfl,rfl,rfl,rfl⟩ (collapseStep_eval n k r s)
  cases B with
  | nil =>
    have h := localRun 0 dummyRow []
    rw [ite_eq_right (show ¬ (0 < (0:ℕ) ∧ r.key = dummyRow.key) by simp)] at h
    exact h
  | cons s B =>
    have h := localRun (s::B).length s (flatten rowWords B ++ dummy)
    by_cases hk : r.key = s.key
    · rw [ite_eq_left ⟨Nat.zero_lt_succ _,hk⟩] at h
      simpa only [push,ite_eq_left hk,state,Part.counted,stepPrefix,Quad.join,List.length_cons,
        flatten,List.flatMap_cons,List.append_assoc,List.nil_append,List.append_nil] using h
    · rw [ite_eq_right (fun h => hk h.2)] at h
      simpa only [push,ite_eq_right hk,state,Part.counted,stepPrefix,Quad.join,List.length_cons,
        flatten,List.flatMap_cons,List.append_assoc,List.nil_append,List.append_nil] using h

private theorem push_length (B : List Row) (r : Row) :
    (push B r).length ≤ B.length+1 := by
  cases B with
  | nil => simp [push]
  | cons s B =>
    by_cases h : r.key = s.key <;> simp [push,h]

private theorem fold_length (X B : List Row) :
    (X.foldl push B).length ≤ X.length+B.length := by
  induction X generalizing B with
  | nil => simp
  | cons r X ih =>
    have h := push_length B r
    have h' := ih (push B r)
    simp only [List.foldl_cons,List.length_cons]
    omega

private theorem state_size (X B : List Row) :
    (state X B).size = 6+6*X.length+5*B.length := by
  simp only [state,Quad.size,List.length_append,flatten_length,dummy,List.length_cons,
    List.length_nil]
  omega

private theorem fold_run (X B : List Row) :
    (Part.pass collapseStep).Runs
      (Part.counted X.length (state X B)) (state [] (X.foldl push B))
      ((Part.pass collapseStep).size*(X.length+1))
      (27+6*(X.length+B.length)+(Part.pass collapseStep).size) := by
  have hs : (Part.pass collapseStep).size = Part.countGate.size+(Part.line collapseStep).size := rfl
  induction X generalizing B with
  | nil =>
    refine (Part.zero_times (Part.line collapseStep) (state [] B)).mono ?_ ?_
    · simp only [List.length_nil,Nat.zero_add,Nat.mul_one]; omega
    · simp only [state_size,List.length_nil]; omega
  | cons r X ih =>
    have hp := push_length B r
    refine (Part.succ_times X.length (push_run X.length r X B) (ih (push B r))).mono ?_ ?_
    · rw [List.length_cons,Nat.mul_succ (Part.pass collapseStep).size (X.length+1)]
      omega
    · simp only [Part.counted_size,state_size,List.length_cons,max_le_iff]
      omega

private theorem reverse_run (B : List Row) :
    (Part.pass reverseStep).Runs (state [] B) ⟨[],flatten rowWords B.reverse,dummy,[]⟩
      ((Part.pass reverseStep).size*(B.length+1))
      (26+10*B.length+(Part.pass reverseStep).size) := by
  let f : Row → Stacks := fun r => ⟨[],[],List.ofFn (rowWords r),[]⟩
  let g : Row → Stacks := fun r => ⟨[],List.ofFn (rowWords r),[],[]⟩
  have h : Part.Moves reverseStep f g := ⟨by intros; rfl,
    by intros; exact ⟨rfl,rfl,rfl,rfl⟩,by intros; rfl⟩
  have flat_empty (L : List Row) : L.flatMap (fun _ => ([] : List ℝ)) = [] :=
    List.flatMap_eq_nil_iff.mpr (by simp)
  have he : batch f B = ⟨[],[],flatten rowWords B,[]⟩ := by
    simp only [f,batch,flat_empty,flatten]
  have ht : batch g B.reverse = ⟨[],flatten rowWords B.reverse,[],[]⟩ := by
    simp only [g,batch,flat_empty,flatten]
  have hr := Part.pass_run h B ⟨[],[],dummy,[]⟩
  rw [he,ht] at hr
  simp only [Quad.join,Part.counted,List.nil_append,List.append_nil] at hr
  refine hr.mono le_rfl ?_
  simp only [Quad.size,flatten_length,List.length_reverse,dummy,List.length_cons,List.length_nil]
  omega

private theorem install_run (X : List Row) :
    (Part.line install).Runs ⟨[(X.length:ℝ),0],flatten pack X,[],[]⟩
      (Part.counted X.length (state X [])) (Part.line install).size
      (22+6*X.length+(Part.line install).size) := by
  have h := Part.line_run install ⟨[],[],[],[]⟩ ⟨[],[],dummy,[]⟩
    ⟨[(X.length:ℝ),0],flatten pack X,[],[]⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  refine h.mono le_rfl ?_
  simp [Quad.join,Quad.size,flatten_length]
  omega

private theorem cleanup_run (L : List ℝ) :
    (Part.line cleanup).Runs ⟨[],L,dummy,[]⟩ ⟨[],L,[],[]⟩
      (Part.line cleanup).size (25+L.length+(Part.line cleanup).size) := by
  have h := Part.line_run cleanup ⟨[],[],dummy,[]⟩ ⟨[],[],[],[]⟩
    ⟨[],L,[],[]⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  exact h.mono le_rfl (by simp [Quad.join,Quad.size,dummy]; omega)

def collapsePart : Part :=
  ((Part.line install).seq (Part.pass collapseStep)).seq
    ((Part.pass reverseStep).seq (Part.line cleanup))

def collapseFactor : ℕ := 30+collapsePart.size

theorem collapse_run (X : List Row) :
    collapsePart.Runs ⟨[(X.length:ℝ),0],flatten pack X,[],[]⟩
      ⟨[],flatten rowWords (collapse X),[],[]⟩
      (collapseFactor*(X.length+1)) (collapseFactor*(X.length+1)) := by
  let B := X.foldl push []
  have hB : B.length ≤ X.length := by simpa [B] using fold_length X []
  change collapsePart.Runs _ ⟨[],flatten rowWords B.reverse,[],[]⟩ _ _
  have h := ((install_run X).join (fold_run X [])).join
    ((reverse_run B).join (cleanup_run (flatten rowWords B.reverse)))
  have hf : 30+(Part.line install).size+(Part.pass collapseStep).size+
      (Part.pass reverseStep).size+(Part.line cleanup).size = collapseFactor := by
    simp only [collapseFactor,collapsePart,Part.seq]
    omega
  have ht := Nat.mul_le_mul_left (Part.pass reverseStep).size hB
  refine h.mono ?_ ?_
  · simp only [← hf,Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega
  · simp only [← hf,Nat.add_mul,Nat.mul_add,max_le_iff,flatten_length,List.length_reverse,
      List.length_nil,Nat.add_zero,Nat.mul_one]
    omega

end
end Lumii.PlaneCut.Ram.Fast
