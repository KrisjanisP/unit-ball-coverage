import Lumii.PlaneCut.Ram.Wide

namespace Lumii.PlaneCut.Ram.Rewrite
noncomputable section
open Device Scan

/-- Evaluate from right to left so the first expression ends up on top. -/
def emit {n : ℕ} (E : List (Expr n)) : List Ins := E.reverse.flatMap Wide.emit

theorem emit_eq {n a : ℕ} {M : Machine} {E : List (Expr n)}
    (h : M.Fits a (emit E)) (v : Fin 15 → ℝ) (s L A S : List ℝ) (u : Fin n → ℝ) :
    ∃ w, M.step^[(emit E).length] (mem a v s (List.ofFn u ++ L) A S) =
      mem (a+(emit E).length) w (E.map (fun e => e.val u) ++ s) (List.ofFn u ++ L) A S := by
  induction E generalizing a v with
  | nil => exact ⟨v,rfl⟩
  | cons e E ih =>
    have he : emit (e::E) = emit E ++ Wide.emit e := by
      simp [emit,List.reverse_cons,List.flatMap_append]
    rw [he] at h
    obtain ⟨w,hw⟩ := ih h.left v
    obtain ⟨z,hz⟩ := Wide.emit_prefix h.right w (E.map (fun f => f.val u) ++ s) L A S u
    refine ⟨z,?_⟩
    rw [he,Wide.iterate_append,hw,hz,List.length_append,Nat.add_assoc]
    rfl

/-- Discard a fixed number of tape 0 words, then fall through. -/
def erase : ℕ → List Ins
  | 0 => []
  | k+1 => [.pop 0 0,.save 14] ++ erase k

theorem erase_eq {a : ℕ} {M : Machine} (X : List ℝ)
    (h : M.Fits a (erase X.length)) (v : Fin 15 → ℝ) (s L A S : List ℝ) :
    ∃ w, M.step^[(erase X.length).length] (mem a v s (X ++ L) A S) =
      mem (a+(erase X.length).length) w s L A S := by
  induction X generalizing a v with
  | nil => exact ⟨v,rfl⟩
  | cons x X ih =>
    have hf : M.Fits a ([.pop 0 0,.save 14] ++ erase X.length) := h
    have he : M.step^[2] (mem a v s (x::(X ++ L)) A S) =
        mem (a+2) (Function.update v 14 x) s (X ++ L) A S := by
      refine hf.left.line rfl ?_
      simp only [Line,pop0,save,pc,or_true,true_and,eq_self]
    obtain ⟨w,hw⟩ := ih hf.right (Function.update v 14 x)
    refine ⟨w,?_⟩
    rw [List.length_cons,erase,Wide.iterate_append,List.length_append]
    simp only [List.cons_append,List.length_cons,List.length_nil,Nat.reduceAdd] at hw ⊢
    rw [he,hw,Nat.add_assoc]

end
end Lumii.PlaneCut.Ram.Rewrite
