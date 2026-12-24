import Lumii.PlaneCut.Ram.TapeSort.Code

namespace Lumii.PlaneCut.Ram.TapeSort
noncomputable section
open Rewrite

variable {α : Type}

theorem unpack_run (p : E) (f : α → Fin 6 → ℝ) (X : List α) (t : ℝ)
    (s L A S : List ℝ) :
    Run p .unpack (stack ((X.length:ℝ)::t::s) L A (flatten f X ++ S))
      (if t ≤ 0 then .ret else .leftCall) (stack s (flatten f X.reverse ++ L) A S)
      (2*X.length+1) (2+s.length+6*X.length+L.length+A.length+S.length) := by
  induction X generalizing L with
  | nil =>
      simp only [List.length_nil,Nat.cast_zero,flat_nil,List.nil_append,List.reverse_nil,
        Nat.mul_zero,Nat.zero_add,Nat.add_zero]
      have h := atom (p := p) (i := .unpack) (j := if t ≤ 0 then .ret else .leftCall)
        (stack [0,t] [] [] []) (stack [] [] [] []) (stack s L A S)
        (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ (by
          simp only [Rule.eval,rules,Tree.eval,weak_branch]
          split
          · split
            · rename_i ht
              change t ≤ 0 at ht
              rw [ite_eq_left ht]
              rfl
            · rename_i ht
              change ¬ t ≤ 0 at ht
              rw [ite_eq_right ht]
              rfl
          · rename_i h0
            change ¬ (0 : ℝ) ≤ 0 at h0
            exact (h0 le_rfl).elim)
      refine h.mono le_rfl ?_
      change s.length+1+1+L.length+A.length+S.length ≤ _
      omega
  | cons x X ih =>
      let k : ℝ := ((X.length+1:ℕ):ℝ)
      have hk : k - 1 = (X.length:ℝ) := by
        simp only [k,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      have hp : ¬ k ≤ 0 := not_le.mpr (by
        change (0 : ℝ) < ((X.length+1:ℕ):ℝ)
        exact_mod_cast Nat.zero_lt_succ X.length)
      have h₁ := atom (p := p) (i := .unpack) (j := .unpackOne)
        (stack [k,t] [] [] []) (stack [k,t] [] [] [])
        (stack s L A (List.ofFn (f x) ++ (flatten f X ++ S)))
        (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ (by
          simp only [Rule.eval,rules,Tree.eval,weak_branch]
          split
          · rename_i h
            exact (hp h).elim
          · rfl)
      have h₂ := atom (p := p) (i := .unpackOne) (j := .unpack)
        (stack [k] [] [] (List.ofFn (f x))) (stack [k-1] (List.ofFn (f x)) [] [])
        (stack (t::s) L A (flatten f X ++ S))
        (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ (by rfl)
      rw [hk] at h₂
      simp only [List.length_cons,flat_cons,List.reverse_cons,flat_append,flat_nil,
        List.append_nil,List.append_assoc]
      refine ((h₁.join h₂).join (ih (List.ofFn (f x) ++ L))).mono (by omega) ?_
      simp only [Quad.join,stack,Quad.size,List.length_append,List.length_cons,
        List.length_nil,List.length_ofFn,flatten_length,max_le_iff]
      omega

theorem spill_run (p : E) (f : α → Fin 6 → ℝ) (X : List α) (s L A S : List ℝ) :
    Run p .spill (stack ((X.length:ℝ)::s) (flatten f X ++ L) A S) .invert
      (stack s L A (flatten f X.reverse ++ S))
      (2*X.length+1) (1+s.length+6*X.length+L.length+A.length+S.length) := by
  induction X generalizing S with
  | nil =>
      simp only [List.length_nil,Nat.cast_zero,flat_nil,List.nil_append,List.reverse_nil,
        Nat.mul_zero,Nat.zero_add,Nat.add_zero]
      have h := atom (p := p) (i := .spill) (j := .invert)
        (stack [0] [] [] []) (stack [] [] [] []) (stack s L A S)
        (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ (by
          simp only [Rule.eval,rules,Tree.eval,weak_branch]
          split
          · rfl
          · rename_i h0
            change ¬ (0 : ℝ) ≤ 0 at h0
            exact (h0 le_rfl).elim)
      refine h.mono le_rfl ?_
      change s.length+1+L.length+A.length+S.length ≤ _
      omega
  | cons x X ih =>
      let k : ℝ := ((X.length+1:ℕ):ℝ)
      have hk : k - 1 = (X.length:ℝ) := by
        simp only [k,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      have hp : ¬ k ≤ 0 := not_le.mpr (by
        change (0 : ℝ) < ((X.length+1:ℕ):ℝ)
        exact_mod_cast Nat.zero_lt_succ X.length)
      have h₁ := atom (p := p) (i := .spill) (j := .spillOne)
        (stack [k] [] [] []) (stack [k] [] [] [])
        (stack s (List.ofFn (f x) ++ (flatten f X ++ L)) A S)
        (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ (by
          simp only [Rule.eval,rules,Tree.eval,weak_branch]
          split
          · rename_i h
            exact (hp h).elim
          · rfl)
      have h₂ := atom (p := p) (i := .spillOne) (j := .spill)
        (stack [k] (List.ofFn (f x)) [] []) (stack [k-1] [] [] (List.ofFn (f x)))
        (stack s (flatten f X ++ L) A S)
        (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ (by rfl)
      rw [hk] at h₂
      simp only [List.length_cons,flat_cons,List.reverse_cons,flat_append,flat_nil,
        List.append_nil,List.append_assoc]
      refine ((h₁.join h₂).join (ih (List.ofFn (f x) ++ S))).mono (by omega) ?_
      simp only [Quad.join,stack,Quad.size,List.length_append,List.length_cons,
        List.length_nil,List.length_ofFn,flatten_length,max_le_iff]
      omega

theorem invert_run (p : E) (f : α → Fin 6 → ℝ) (X : List α) (s L A S : List ℝ) :
    Run p .invert (stack ((X.length:ℝ)::s) L A (flatten f X ++ S)) .merge
      (stack s L (flatten f X.reverse ++ A) S)
      (2*X.length+1) (1+s.length+6*X.length+L.length+A.length+S.length) := by
  induction X generalizing A with
  | nil =>
      simp only [List.length_nil,Nat.cast_zero,flat_nil,List.nil_append,List.reverse_nil,
        Nat.mul_zero,Nat.zero_add,Nat.add_zero]
      have h := atom (p := p) (i := .invert) (j := .merge)
        (stack [0] [] [] []) (stack [] [] [] []) (stack s L A S)
        (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ (by
          simp only [Rule.eval,rules,Tree.eval,weak_branch]
          split
          · rfl
          · rename_i h0
            change ¬ (0 : ℝ) ≤ 0 at h0
            exact (h0 le_rfl).elim)
      refine h.mono le_rfl ?_
      change s.length+1+L.length+A.length+S.length ≤ _
      omega
  | cons x X ih =>
      let k : ℝ := ((X.length+1:ℕ):ℝ)
      have hk : k - 1 = (X.length:ℝ) := by
        simp only [k,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      have hp : ¬ k ≤ 0 := not_le.mpr (by
        change (0 : ℝ) < ((X.length+1:ℕ):ℝ)
        exact_mod_cast Nat.zero_lt_succ X.length)
      have h₁ := atom (p := p) (i := .invert) (j := .invertOne)
        (stack [k] [] [] []) (stack [k] [] [] [])
        (stack s L A (List.ofFn (f x) ++ (flatten f X ++ S)))
        (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ (by
          simp only [Rule.eval,rules,Tree.eval,weak_branch]
          split
          · rename_i h
            exact (hp h).elim
          · rfl)
      have h₂ := atom (p := p) (i := .invertOne) (j := .invert)
        (stack [k] [] [] (List.ofFn (f x))) (stack [k-1] [] (List.ofFn (f x)) [])
        (stack s L A (flatten f X ++ S))
        (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ (by rfl)
      rw [hk] at h₂
      simp only [List.length_cons,flat_cons,List.reverse_cons,flat_append,flat_nil,
        List.append_nil,List.append_assoc]
      refine ((h₁.join h₂).join (ih (List.ofFn (f x) ++ A))).mono (by omega) ?_
      simp only [Quad.join,stack,Quad.size,List.length_append,List.length_cons,
        List.length_nil,List.length_ofFn,flatten_length,max_le_iff]
      omega

end
end Lumii.PlaneCut.Ram.TapeSort
