import Lumii.PlaneCut.Ram.Part.Choose
import Lumii.PlaneCut.Ram.Part.Transfer
import Lumii.PlaneCut.Ram.Dfs.ABI
import Lumii.PlaneCut.Weighted.Stage

/-! Dispatch by cut tag, then keep the previous answer on an equal score. -/

namespace Lumii.PlaneCut.Ram.Boundary
noncomputable section
open Input Direct Rewrite

def isVertex : Cut → Bool
  | .vertex _ => true
  | .edge _ => false

def dispatch : Rule Bool :=
  let d : List (Expr 9) := [.load 1,.load 3,.load 4,.load 5,.load 6,.load 7,.load 8,
    .load 1,.load 0,.load 2,.load 1,.load 0]
  ⟨3,6,0,0,.test (.weak (.load 3) .zero) (.send true ⟨d,[],[],[]⟩)
    (.send false ⟨d,[],[],[]⟩)⟩

def call (n k : ℕ) (b : ℝ) (f : Cut) : Stacks :=
  ⟨[n,k,b],List.ofFn (cutWords f),[],[]⟩

def frame (n k : ℕ) (b : ℝ) (r : Answer) (s : List ℝ) :=
  (n:ℝ)::(k:ℝ)::b::(Dfs.ans r ++ s)

def operands (k : ℕ) (b : ℝ) (f : Cut) (s : List ℝ) :=
  (k:ℝ)::(List.ofFn (cutWords f) ++ (k:ℝ)::b::s)

theorem dispatch_eval (n k : ℕ) (b : ℝ) (f : Cut) :
    dispatch.eval (call n k b f) =
      (isVertex f,⟨operands k b f [n,k,b],[],[],[]⟩) := by
  have ht : (1 ≤ ((Expr.load (3 : Fin 9)).weak .zero).val ((call n k b f).inputs 9)) ↔
      isVertex f = true := by
    rw [show ∀ (a b : Expr 9) v, (1 ≤ (a.weak b).val v) ↔ a.val v ≤ b.val v from Expr.yes_weak]
    change (cutWords f 0 ≤ 0) ↔ _
    cases f with
    | vertex => simp [cutWords,isVertex]
    | edge z => cases z with
      | wall => norm_num [cutWords,isVertex]
      | arc _ u => cases u <;> norm_num [cutWords,isVertex]
  rw [Rule.eval,dispatch,Tree.eval]
  split
  · rename_i h; rw [ht.mp h]; rfl
  · rename_i h; rw [Bool.eq_false_iff.mpr (h ∘ ht.mpr)]; rfl

def select : Rule Unit :=
  let pick : Expr 9 → Expr 9 → Expr 9 := fun old next => .le (.load 6) (.load 0) old next
  ⟨9,0,0,0,.send () ⟨[.load 5,.load 4,.load 3,pick (.load 2) (.load 8),
    pick (.load 1) (.load 7),pick (.load 0) (.load 6)],[],[],[]⟩⟩

theorem select_run (n k : ℕ) (b : ℝ) (r h : Answer) (s L A S : List ℝ) :
    (Part.line select).Runs ⟨Dfs.ans h ++ frame n k b r s,L,A,S⟩
      ⟨frame n k b (best r h) s,L,A,S⟩
      (Part.line select).size (29+s.length+L.length+A.length+S.length+(Part.line select).size) := by
  have ht := Part.line_run select ⟨Dfs.ans h ++ frame n k b r [],[],[],[]⟩
    ⟨frame n k b (best r h) [],[],[],[]⟩ ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ (by
      change ((),(⟨[n,k,b,if h.2 ≤ r.2 then r.1 0 else h.1 0,
        if h.2 ≤ r.2 then r.1 1 else h.1 1,if h.2 ≤ r.2 then r.2 else h.2],
        [],[],[]⟩ : Stacks)) = _
      unfold best
      by_cases he : h.2 ≤ r.2
      · simp only [he,ite_true,ite_eq_right (not_lt.mpr he)]; rfl
      · simp only [he,ite_false,ite_eq_left (lt_of_not_ge he)]; rfl)
  refine ht.mono le_rfl ?_
  rw [Quad.join_size]
  simp only [Quad.size,frame,Dfs.ans,List.length_cons,List.length_append,List.length_nil]
  omega

end
end Lumii.PlaneCut.Ram.Boundary
