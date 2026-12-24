import Lumii.PlaneCut.Ram.Dfs.ABI

/-!
Select a leaf body by the number of input rows, saving the rows in reverse
word order on tape 1. Restore the original order by transferring them back.
-/

namespace Lumii.PlaneCut.Ram.Leaf
noncomputable section
open Input Direct Device Control Scan

private def selectHead (a b : ℕ) : List Ins := [.pop 0 (a+3),.push 1,.jump b]

private def selectRest : List Ins :=
  [.pop 0 0,.push 1,.pop 0 0,.push 1,.pop 0 0,.push 1,.pop 0 0,.push 1]

def select (body : ℕ → List Ins) (a i fuel : ℕ) : List Ins :=
  match fuel with
  | 0 => []
  | fuel+1 =>
    let b := a+3+(body i).length
    selectHead a b ++ (body i ++ (selectRest ++ select body (b+8) (i+1) fuel))

private theorem select_skip_eq {M : Machine} {a b : ℕ}
    (hh : M.Fits a (selectHead a b)) (hr : M.Fits b selectRest)
    (v : Fin 15 → ℝ) (s L A S : List ℝ) (r : Row) :
    M.step^[11] (mem a v s (words r ++ L) A S) =
      mem (b+8) v s L ((words r).reverse ++ A) S := by
  have he (x : ℝ) (T : List ℝ) :
      M.step^[3] (mem a v s (x::T) A S) = mem b v s T (x::A) S := by
    refine hh.line rfl ?_
    simp only [selectHead,Line,pop0,push1,Dfs.jump,pc,or_true,true_or,true_and,eq_self]
  rw [show 11 = 8+3 by rfl,Function.iterate_add_apply]
  simp only [words,List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append,he]
  refine hr.line rfl ?_
  simp only [selectRest,Line,pop0,push1,pc,or_true,true_and,eq_self,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]

theorem select_eq {M : Machine} {body : ℕ → List Ins} {a i fuel : ℕ}
    (h : M.Fits a (select body a i fuel)) (v : Fin 15 → ℝ) (s : List ℝ)
    (L : List Row) (A S : List ℝ) (hL : L.length < fuel) :
    ∃ p j, j+(body (i+L.length)).length ≤ (select body a i fuel).length ∧
      M.Fits p (body (i+L.length)) ∧
      M.step^[j] (mem a v s (flatten rowWords L) A S) =
        mem p v s [] ((flatten rowWords L).reverse ++ A) S := by
  induction fuel generalizing a i L A with
  | zero => omega
  | succ fuel ih =>
    rw [select] at h ⊢
    cases L with
    | nil =>
      have hh : M.Fits a ([.pop 0 (a+3)] ++ [.push 1,.jump (a+3+(body i).length)]) :=
        h.left
      refine ⟨a+3,1,?_,?_,?_⟩
      · simp only [List.length_nil,add_zero,List.length_append,selectHead,List.length_cons]
        omega
      · simpa only [List.length_nil,add_zero] using
          (show M.Fits (a+3) (body i) from h.right.left)
      · exact hh.left.single (mem a v s [] A S) rfl
    | cons r L =>
      have hr : M.Fits (a+3+(body i).length) selectRest := h.right.right.left
      have ht : M.Fits (a+3+(body i).length+8)
          (select body (a+3+(body i).length+8) (i+1) fuel) := h.right.right.right
      have hlen : L.length < fuel := by rw [List.length_cons] at hL; omega
      obtain ⟨p,j,hj,hp,he⟩ := ih ht L ((words r).reverse ++ A) hlen
      have hi : i+(r::L).length = i+1+L.length := by simp only [List.length_cons]; omega
      refine ⟨p,j+11,?_,?_,?_⟩
      · rw [hi]
        simp only [List.length_append,selectHead,selectRest,List.length_cons,List.length_nil]
        omega
      · rwa [hi]
      · change M.step^[j+11] (mem a v s (words r ++ flatten rowWords L) A S) =
          mem p v s [] ((words r ++ flatten rowWords L).reverse ++ A) S
        rw [Function.iterate_add_apply,select_skip_eq h.left hr,he,List.reverse_append,
          List.append_assoc]

def restore : ℕ → List Ins
  | 0 => []
  | k+1 => [.pop 1 0,.push 0] ++ restore k

theorem restore_eq {M : Machine} {a k : ℕ} (h : M.Fits a (restore k))
    (v : Fin 15 → ℝ) (s L A S : List ℝ) (hA : A.length = k) :
    M.step^[(restore k).length] (mem a v s L A S) =
      mem (a+(restore k).length) v s (A.reverse ++ L) [] S := by
  induction k generalizing a L A with
  | zero =>
    have hnil := List.length_eq_zero_iff.mp hA
    subst A
    rfl
  | succ k ih =>
    cases A with
    | nil => simp at hA
    | cons x A =>
      rw [restore] at h ⊢
      have he : M.step^[2] (mem a v s L (x::A) S) =
          mem (a+2) v s (x::L) A S := by
        refine h.left.line rfl ?_
        simp only [Line,pop1,push0,pc,or_true,true_and,eq_self]
      have hr : M.Fits (a+2) (restore k) := h.right
      have ht := ih hr (x::L) A (by simpa only [List.length_cons,Nat.succ.injEq] using hA)
      simp only [List.length_append]
      change M.step^[2+(restore k).length] (mem a v s L (x::A) S) =
        mem (a+(2+(restore k).length)) v s ((x::A).reverse ++ L) [] S
      rw [Nat.add_comm 2 (restore k).length,Function.iterate_add_apply,he,ht,
        List.reverse_cons,List.append_assoc,List.singleton_append]
      congr 1
      omega

end
end Lumii.PlaneCut.Ram.Leaf
