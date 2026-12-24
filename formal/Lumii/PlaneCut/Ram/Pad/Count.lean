import Lumii.PlaneCut.Ram.Part

/-!
Count the rows on tape 0, reversing their words onto tape 1. The
loop tests physical tape emptiness, not a sentinel on the operand stack.
-/

namespace Lumii.PlaneCut.Ram.Pad
noncomputable section
open Input Device Scan Rewrite Control

private def countLoop (a z : ℕ) : List Ins :=
  [.pop 0 z,.push 1,.pop 0 z,.push 1,.pop 0 z,.push 1,.pop 0 z,.push 1,
   .pop 0 z,.push 1,.scalar .one,.scalar .add,.jump a]

def count : Part where
  size := 14
  code a z := [.scalar .zero] ++ countLoop (a+1) z
  length _ _ := rfl

private theorem count_one (a : ℕ) (v : Fin 15 → ℝ) (s L A S : List ℝ) :
    act (.scalar .one) (mem a v s L A S) = mem (a+1) v (1::s) L A S := rfl

private theorem count_flatten (r : Row) (X : List Row) :
    flatten rowWords (r::X) = words r ++ flatten rowWords X := rfl

variable {M : Machine} {a z : ℕ}

private theorem count_pass (h : M.Fits a (countLoop a z)) (v : Fin 15 → ℝ)
    (e : ℝ) (r : Row) (s L A S : List ℝ) :
    M.step^[13] (mem a v (e::s) (words r ++ L) A S) =
      mem a v ((e+1)::s) L ((words r).reverse ++ A) S := by
  refine h.line rfl ?_
  simp only [countLoop,words,List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append,
    Line,Scan.pop0,Scan.push1,count_one,Scan.add,Scan.pc,eq_self,or_true,true_or,true_and,
    List.reverse_cons,List.reverse_nil]
  rfl

private theorem count_empty (h : M.Fits a (countLoop a z)) (v : Fin 15 → ℝ)
    (s A S : List ℝ) :
    M.step^[1] (mem a v s [] A S) = mem z v s [] A S := by
  have hf : M.Fits a ([.pop 0 z] ++ (countLoop a z).tail) := h
  exact hf.left.single _ rfl

private theorem count_trip (h : M.Fits a (countLoop a z)) (v : Fin 15 → ℝ)
    (e : ℝ) (X : List Row) (s A S : List ℝ) :
    Trip M.step Store.width (mem a v (e::s) (flatten rowWords X) A S)
      (mem z v ((e+(X.length:ℝ))::s) [] ((flatten rowWords X).reverse ++ A) S)
      (13*X.length+1) (36+5*X.length+s.length+A.length+S.length) := by
  induction X generalizing e A with
  | nil =>
      simp only [flatten,List.flatMap_nil,List.reverse_nil,List.nil_append,List.length_nil,
        Nat.cast_zero,add_zero,Nat.mul_zero,Nat.zero_add]
      apply (M.trip_of_eq (count_empty h v (e::s) A S)).mono le_rfl
      simp only [mem_width,List.length_cons,List.length_nil]
      omega
  | cons r X ih =>
      have he : e+((r::X).length:ℝ) = (e+1)+(X.length:ℝ) := by
        simp only [List.length_cons,Nat.cast_succ]
        ac_rfl
      rw [he,count_flatten,List.reverse_append,List.append_assoc]
      apply ((M.trip_of_eq (count_pass h v e r s (flatten rowWords X) A S)).join
        (ih (e+1) ((words r).reverse ++ A))).mono
      · simp only [List.length_cons]; omega
      · simp only [max_le_iff,mem_width,flatten_length,List.length_cons,List.length_append,
          List.length_reverse,words_length]
        omega

theorem count_run (X : List Row) (s A S : List ℝ) :
    count.Runs ⟨s,flatten rowWords X,A,S⟩
      ⟨(X.length:ℝ)::s,[],(flatten rowWords X).reverse ++ A,S⟩
      (13*X.length+2) (36+5*X.length+s.length+A.length+S.length) := by
  intro M a z hf v
  change M.Fits a ([.scalar .zero] ++ countLoop (a+1) z) at hf
  have h₀ : M.step^[1] (mem a v s (flatten rowWords X) A S) =
      mem (a+1) v (0::s) (flatten rowWords X) A S := hf.left.single _ rfl
  have h := count_trip hf.right v 0 X s A S
  rw [zero_add] at h
  refine ⟨v,((M.trip_of_eq h₀).join h).mono (by omega) ?_⟩
  simp only [max_le_iff,mem_width,flatten_length]
  omega

end
end Lumii.PlaneCut.Ram.Pad
