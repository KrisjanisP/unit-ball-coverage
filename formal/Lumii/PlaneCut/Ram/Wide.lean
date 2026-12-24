import Lumii.PlaneCut.Ram.Scan

/-!
Evaluate expressions whose inputs lie on tape 0 rather than in registers.
An indexed load parks the preceding words on tape 1 and restores them
after reading the selected word through register 14.
-/

namespace Lumii.PlaneCut.Ram.Wide
noncomputable section
open Input Direct Device Control Scan

private def peek : ℕ → List Ins
  | 0 => [.pop 0 0,.save 14,.scalar (.load 14),.push 0,.scalar (.load 14)]
  | i+1 => [.pop 0 0,.push 1] ++ (peek i ++ [.pop 1 0,.push 0])

private def emitInst {n : ℕ} : Inst n → List Ins
  | .load i => peek i.val
  | .zero => [.scalar .zero]
  | .one => [.scalar .one]
  | .add => [.scalar .add]
  | .sub => [.scalar .sub]
  | .mul => [.scalar .mul]
  | .div => [.scalar .div]
  | .root => [.scalar .root]
  | .le => [.scalar .le]

def emit {n : ℕ} (e : Expr n) : List Ins := e.code.flatMap emitInst

theorem iterate_append (M : Machine) (p q : List Ins) (x : Mem) :
    M.step^[(p ++ q).length] x = M.step^[q.length] (M.step^[p.length] x) := by
  rw [List.length_append,Nat.add_comm p.length q.length,Function.iterate_add_apply]

private theorem peek_eq {i a : ℕ} {M : Machine} (h : M.Fits a (peek i))
    (v : Fin 15 → ℝ) (s L A S : List ℝ) (hi : i < L.length) :
    ∃ w, M.step^[(peek i).length] (mem a v s L A S) =
      mem (a+(peek i).length) w (L[i] :: s) L A S := by
  induction i generalizing a v L A with
  | zero =>
    cases L with
    | nil => simp at hi
    | cons x L =>
      refine ⟨Function.update v 14 x,h.line rfl ?_⟩
      simp only [peek,Line,pop0,save,load,Function.update_self,push0,pc,
        eq_self,or_true,true_and,List.getElem_cons_zero]
      rfl
  | succ i ih =>
    cases L with
    | nil => simp at hi
    | cons x L =>
      have hf : M.Fits a ([.pop 0 0,.push 1] ++ (peek i ++ [.pop 1 0,.push 0])) := h
      have hstart : M.step^[2] (mem a v s (x::L) A S) = mem (a+2) v s L (x::A) S := by
        refine hf.left.line rfl ?_
        simp only [Line,pop0,push1,pc,eq_self,or_true,true_and]
      have hi' : i < L.length := by simpa using hi
      obtain ⟨w,hw⟩ := ih hf.right.left v L (x::A) hi'
      have hend : M.step^[2] (mem (a+2+(peek i).length) w (L[i]::s) L (x::A) S) =
          mem (a+2+(peek i).length+2) w (L[i]::s) (x::L) A S := by
        refine hf.right.right.line rfl ?_
        simp only [Line,pop1,push0,pc,eq_self,or_true,true_and]
      refine ⟨w,?_⟩
      rw [peek,iterate_append,iterate_append]
      simp only [List.getElem_cons_succ,List.length_append,List.length_cons,List.length_nil] at hw ⊢
      rw [hstart,hw,hend]
      congr 1
      omega

private def inputAt {n : ℕ} (L : List ℝ) (hl : n ≤ L.length) (i : Fin n) : ℝ :=
  L[i.val]'(by omega)

private theorem scalar_eq {a : ℕ} {M : Machine} {j : Inst 15} {v : Fin 15 → ℝ}
    {s t L A S : List ℝ} (h : M.Fits a [.scalar j]) (hr : run v [j] s = some t) :
    M.step^[1] (mem a v s L A S) = mem (a+1) v t L A S := by
  refine h.line rfl ?_
  simp [Line,act,mem,hr]

private theorem emitInst_eq {n a : ℕ} {M : Machine} {j : Inst n} (h : M.Fits a (emitInst j))
    (v : Fin 15 → ℝ) (s t L A S : List ℝ) (hl : n ≤ L.length)
    (hr : run (inputAt L hl) [j] s = some t) :
    ∃ w, M.step^[(emitInst j).length] (mem a v s L A S) =
      mem (a+(emitInst j).length) w t L A S := by
  cases j with
  | load i =>
    have ht : inputAt L hl i :: s = t := Option.some.inj hr
    subst t
    exact peek_eq h v s L A S (by omega)
  | _ =>
    refine ⟨v,scalar_eq h ?_⟩
    first
    | exact hr
    | revert hr
      -- Only `load` reads registers; `le` inspects at most four operands.
      rcases s with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨b, s⟩⟩⟩⟩ <;> exact id

private theorem emitList_eq {n a : ℕ} {M : Machine} {p : List (Inst n)}
    (h : M.Fits a (p.flatMap emitInst)) (v : Fin 15 → ℝ) (s t L A S : List ℝ)
    (hl : n ≤ L.length) (hr : run (inputAt L hl) p s = some t) :
    ∃ w, M.step^[(p.flatMap emitInst).length] (mem a v s L A S) =
      mem (a+(p.flatMap emitInst).length) w t L A S := by
  induction p generalizing a v s with
  | nil =>
    have ht : s = t := Option.some.inj hr
    subst t
    exact ⟨v,rfl⟩
  | cons j p ih =>
    have hf : M.Fits a (emitInst j ++ p.flatMap emitInst) := h
    rw [show j::p = [j] ++ p from rfl,run_append] at hr
    cases he : run (inputAt L hl) [j] s with
    | none => simp [he] at hr
    | some u =>
      obtain ⟨w,hw⟩ := emitInst_eq hf.left v s u L A S hl he
      obtain ⟨z,hz⟩ := ih hf.right w u (by simpa only [he,Option.bind_some] using hr)
      refine ⟨z,?_⟩
      rw [List.flatMap_cons,iterate_append,hw,hz,List.length_append,Nat.add_assoc]

theorem emit_eq {n a : ℕ} {M : Machine} {e : Expr n} (h : M.Fits a (emit e))
    (v : Fin 15 → ℝ) (s L A S : List ℝ) (hl : L.length = n) :
    ∃ w, M.step^[(emit e).length] (mem a v s L A S) =
      mem (a+(emit e).length) w (e.val (fun i => L[i.val]'(by omega)) :: s) L A S :=
  emitList_eq h v s _ L A S hl.ge (e.run_code (inputAt L hl.ge) s)

/-- Read the leading array even when tape 0 also contains caller data. -/
theorem emit_prefix {n a : ℕ} {M : Machine} {e : Expr n} (h : M.Fits a (emit e))
    (v : Fin 15 → ℝ) (s L A S : List ℝ) (u : Fin n → ℝ) :
    ∃ w, M.step^[(emit e).length] (mem a v s (List.ofFn u ++ L) A S) =
      mem (a+(emit e).length) w (e.val u :: s) (List.ofFn u ++ L) A S := by
  have hl : n ≤ (List.ofFn u ++ L).length := by simp
  have hu : inputAt _ hl = u := by
    funext j
    rw [inputAt,List.getElem_append_left (by simp)]
    exact List.getElem_ofFn ..
  exact emitList_eq h v s _ _ A S hl (by rw [hu,e.run_code])

end
end Lumii.PlaneCut.Ram.Wide
