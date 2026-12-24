import Lumii.PlaneCut.Ram.Scan

/-!
Use tape 1 to reverse the input, then rebuild tape 0 while prepending a
second copy to tape 2. Only row register 10 is used as scratch.
-/

namespace Lumii.PlaneCut.Ram.Scan.Copy
noncomputable section
open Device Control

def moveCode (a : ℕ) : List Ins := [.pop 0 (a+3),.push 1,.jump a]

private def copyCode (a : ℕ) : List Ins :=
  [.pop 1 (a+10),.save 10,.scalar (.load 10),.push 0,
   .scalar (.load 10),.push 2,.jump (a+3)]

def code (a : ℕ) : List Ins := moveCode a ++ copyCode a

theorem code_length (a : ℕ) : (code a).length = 10 := rfl

private structure Wired (M : Machine) (a : ℕ) : Prop where
  move : M.Fits a (moveCode a)
  copy : M.Fits (a+3) (copyCode a)

variable {M : Machine} {a : ℕ}

private theorem wired (h : M.Fits a (code a)) : Wired M a := by
  unfold code at h
  exact ⟨h.left,h.right⟩

private theorem move_eq (h : M.Fits a (moveCode a)) (u : Fin 15 → ℝ) (x : ℝ) (L A P : List ℝ) :
    M.step^[3] (mem a u [] (x::L) A P) = mem a u [] L (x::A) P := by
  refine h.line rfl ?_
  simp only [moveCode,Line,pop0,push1,pc,or_true,true_or,true_and,eq_self]
  rfl

private theorem copy_eq (h : Wired M a) (c : Direct.Cell) (v : Fin 5 → ℝ)
    (x : ℝ) (L A P : List ℝ) :
    M.step^[7] (mem (a+3) (regs c v) [] L (x::A) P) =
      mem (a+3) (regs c (Function.update v 0 x)) [] (x::L) A (x::P) := by
  refine h.copy.line rfl ?_
  simp only [copyCode,Line,pop1,save,load,Function.update_self,
    push0,push2,pc,or_true,true_or,true_and,eq_self]
  change mem _ _ _ _ _ _ = _
  congr 1
  funext j; fin_cases j <;> rfl

private theorem move_empty (h : M.Fits a (moveCode a)) (u : Fin 15 → ℝ) (A P : List ℝ) :
    M.step^[1] (mem a u [] [] A P) = mem (a+3) u [] [] A P := by
  have hp : M.Fits a ([.pop 0 (a+3)] ++ [.push 1,.jump a]) := h
  rw [Function.iterate_one, hp.left.single _ rfl]
  rfl

private theorem copy_empty (h : Wired M a) (u : Fin 15 → ℝ) (L P : List ℝ) :
    M.step^[1] (mem (a+3) u [] L [] P) = mem (a+10) u [] L [] P := by
  have hp : M.Fits (a+3) ([.pop 1 (a+10)] ++ [.save 10,.scalar (.load 10),.push 0,
      .scalar (.load 10),.push 2,.jump (a+3)]) := h.copy
  rw [Function.iterate_one, hp.left.single _ rfl]
  rfl

theorem move_trip (h : M.Fits a (moveCode a)) (u : Fin 15 → ℝ) (L A P : List ℝ) :
    Trip M.step Store.width (mem a u [] L A P) (mem (a+3) u [] [] (L.reverse ++ A) P)
      (3*L.length+1) (23+L.length+A.length+P.length) := by
  induction L generalizing A with
  | nil =>
      simpa only [List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero,Nat.zero_add]
        using (M.trip_of_eq (move_empty h u A P)).mono le_rfl (by rw [mem_width]; simp)
  | cons x L ih =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      apply ((M.trip_of_eq (move_eq h u x L A P)).join (ih (x::A))).mono
      · simp only [List.length_cons]; omega
      · rw [max_le_iff,mem_width]
        simp only [List.length_nil,List.length_cons]
        omega

private theorem copy_trip (h : Wired M a) (c : Direct.Cell) (v : Fin 5 → ℝ) (L A P : List ℝ) :
    ∃ w, Trip M.step Store.width (mem (a+3) (regs c v) [] L A P)
      (mem (a+10) (regs c w) [] (A.reverse ++ L) [] (A.reverse ++ P))
      (7*A.length+1) (27+2*A.length+L.length+P.length) := by
  induction A generalizing v L P with
  | nil =>
      refine ⟨v,?_⟩
      simpa only [List.reverse_nil,List.nil_append,List.length_nil,Nat.mul_zero,Nat.zero_add]
        using (M.trip_of_eq (copy_empty h (regs c v) L P)).mono le_rfl
          (by rw [mem_width]; simp)
  | cons x A ih =>
      obtain ⟨w,hw⟩ := ih (Function.update v 0 x) (x::L) (x::P)
      refine ⟨w,?_⟩
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,
        List.append_assoc,List.singleton_append]
      apply ((M.trip_of_eq (copy_eq h c v x L A P)).join hw).mono
      · simp only [List.length_cons]; omega
      · rw [max_le_iff,mem_width]
        simp only [List.length_nil,List.length_cons]
        omega

theorem copy_spec {M : Machine} {a : ℕ} (h : M.Fits a (code a)) (c : Direct.Cell)
    (v : Fin 5 → ℝ) (L P : List ℝ) :
    ∃ w, Control.Trip M.step Store.width (mem a (regs c v) [] L [] P)
      (mem (a+10) (regs c w) [] L [] (L ++ P))
      (10*L.length+2) (30 + 2*L.length+P.length) := by
  have hw := wired h
  have hm := move_trip hw.move (regs c v) L [] P
  rw [List.append_nil,List.length_nil,Nat.add_zero] at hm
  obtain ⟨w,hc⟩ := copy_trip hw c v [] L.reverse P
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,Nat.add_zero] at hc
  refine ⟨w,(hm.join hc).mono (by omega) ?_⟩
  rw [max_le_iff]; omega

end
end Lumii.PlaneCut.Ram.Scan.Copy
