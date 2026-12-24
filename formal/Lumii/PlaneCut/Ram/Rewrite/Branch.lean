import Lumii.PlaneCut.Ram.Rewrite
import Lumii.PlaneCut.Ram.Rewrite.Emit

/-!
Evaluate a scalar guard before jumping over the false branch or
falling through. Both paths consume the comparison operands.
-/

namespace Lumii.PlaneCut.Ram.Rewrite
noncomputable section
open Device Scan

variable {n a : ℕ} {M : Machine}

def guard (g : Expr n) (b : ℕ) : List Ins :=
  [.scalar .one] ++ (Wide.emit g ++ [.branch b])

def guardSize (g : Expr n) := 1+((Wide.emit g).length+1)

theorem guard_length (g : Expr n) (b : ℕ) : (guard g b).length = guardSize g := by
  rw [guard,List.length_append,List.length_append]; rfl

theorem guard_eq {g : Expr n} {b : ℕ} (h : M.Fits a (guard g b))
    (v : Fin 15 → ℝ) (s L A S : List ℝ) (u : Fin n → ℝ) :
    ∃ w, M.step^[guardSize g] (mem a v s (List.ofFn u ++ L) A S) =
      mem (if 1 ≤ g.val u then b else a+guardSize g) w s (List.ofFn u ++ L) A S := by
  unfold guard at h
  let T := List.ofFn u ++ L
  have ho : M.step^[1] (mem a v s T A S) = mem (a+1) v (1::s) T A S :=
    h.left.single _ rfl
  obtain ⟨w,hw⟩ := Wide.emit_prefix (a := a+1) h.right.left v (1::s) L A S u
  have he : M.step^[1] (mem (a+1+(Wide.emit g).length) w (g.val u::1::s) T A S) =
      mem (if 1 ≤ g.val u then b else a+1+(Wide.emit g).length+1) w s T A S :=
    h.right.right.single _ rfl
  have len : a+1+(Wide.emit g).length+1 = a+guardSize g := by unfold guardSize; omega
  rw [len] at he
  refine ⟨w,?_⟩
  rw [← guard_length g b,guard,Wide.iterate_append,Wide.iterate_append]
  change M.step^[1] (M.step^[(Wide.emit g).length] (M.step^[1] (mem a v s T A S))) = _
  rw [ho]
  unfold T at he ⊢
  rw [hw,he,← guard,guard_length]

end
end Lumii.PlaneCut.Ram.Rewrite
