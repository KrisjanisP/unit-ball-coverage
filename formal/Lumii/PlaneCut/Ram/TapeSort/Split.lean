import Lumii.PlaneCut.Ram.TapeSort.Code

namespace Lumii.PlaneCut.Ram.TapeSort
noncomputable section
open Rewrite

variable {α : Type}

/-- After parking `i` rows, move the rest of the left half onto the auxiliary tape. -/
private theorem split_from (p : E) (f : α → Fin 6 → ℝ) (X Y : List α)
    (i : ℕ) (hl : Y.length ≤ i+X.length) (hu : i+X.length ≤ Y.length+1)
    (s L A S : List ℝ) :
    Run p .split (stack ((i:ℝ)::((X.length+Y.length:ℕ):ℝ)::s) (flatten f (X++Y) ++ L) A S)
      .enter (stack ((Y.length:ℝ)::1::((i+X.length:ℕ):ℝ)::(Y.length:ℝ)::s)
        (flatten f Y ++ L) A (flatten f X.reverse ++ S))
      (2*X.length+1) (2+s.length+6*(X.length+Y.length)+L.length+A.length+S.length) := by
  induction X generalizing i S with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, Nat.zero_add, List.nil_append,
      List.reverse_nil, flat_nil] at hl ⊢
    have he : (Y.length:ℝ) ≤ (i:ℝ) := by exact_mod_cast hl
    have h := atom (p := p) (i := .split) (j := .enter)
      (stack [i,Y.length] [] [] []) (stack [Y.length,1,i,Y.length] [] [] [])
      (stack s (flatten f Y ++ L) A S)
      (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ (by
        simp only [Rule.eval,rules,Tree.eval,weak_branch]
        split
        · rfl
        · rename_i h; exact (h he).elim)
    refine h.mono (by omega) ?_
    change (stack ((i:ℝ)::(Y.length:ℝ)::s) (flatten f Y ++ L) A S).size ≤ _
    simp only [stack_size,List.length_cons,List.length_append,flatten_length]
    omega
  | cons x X ih =>
    let m := X.length+Y.length
    have hm : (x::X).length + Y.length = m+1 := by
      dsimp only [m, List.length_cons]
      omega
    have hi : i+(x::X).length = (i+1)+X.length := by
      simp only [List.length_cons]
      omega
    have he : ¬ ((m+1:ℕ):ℝ) ≤ (i:ℝ) := by
      apply not_le.mpr
      have h : i < m+1 := by
        simp only [List.length_cons] at hu
        dsimp only [m]
        omega
      exact_mod_cast h
    have htest := atom (p := p) (i := .split) (j := .take)
      (stack [i,((m+1:ℕ):ℝ)] [] [] []) (stack [i,((m+1:ℕ):ℝ)] [] [] [])
      (stack s (List.ofFn (f x) ++ (flatten f (X++Y) ++ L)) A S)
      (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ (by
        simp only [Rule.eval,rules,Tree.eval,weak_branch]
        split
        · rename_i h; exact (he h).elim
        · rfl)
    have htake := atom (p := p) (i := .take) (j := .split)
      (stack [i,((m+1:ℕ):ℝ)] (List.ofFn (f x)) [] [])
      (stack [((i+1:ℕ):ℝ),m] [] [] (List.ofFn (f x)))
      (stack s (flatten f (X++Y) ++ L) A S)
      (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ (by
        change (Label.split, stack [(i:ℝ)+1,((m+1:ℕ):ℝ)-1] [] [] (List.ofFn (f x))) = _
        simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right])
    have hrest := ih (i+1) (by rwa [← hi]) (by rwa [← hi]) (List.ofFn (f x) ++ S)
    have h := htest.join (htake.join hrest)
    rw [hm,hi,List.cons_append,flat_cons,List.reverse_cons,flat_append f X.reverse [x],
      flat_cons f x [],flat_nil,List.append_nil]
    simp only [List.append_assoc]
    refine h.mono (by simp only [List.length_cons]; omega) ?_
    rw [max_le_iff,max_le_iff]
    have hwidth : (stack ((i:ℝ)::((m+1:ℕ):ℝ)::s)
        (List.ofFn (f x) ++ (flatten f (X++Y) ++ L)) A S).size ≤
        2+s.length+6*(m+1)+L.length+A.length+S.length := by
      simp only [stack_size,List.length_cons,List.length_append,List.length_ofFn,flatten_length]
      dsimp only [m]
      omega
    refine ⟨hwidth,hwidth,?_⟩
    simp only [List.length_append,List.length_ofFn]
    dsimp only [m]
    omega

theorem split_run (p : E) (f : α → Fin 6 → ℝ) (X Y : List α)
    (hl : Y.length ≤ X.length) (hu : X.length ≤ Y.length+1) (s L A S : List ℝ) :
    Run p .split (stack (0::((X.length+Y.length:ℕ):ℝ)::s) (flatten f (X++Y) ++ L) A S)
      .enter (stack ((Y.length:ℝ)::1::(X.length:ℝ)::(Y.length:ℝ)::s)
        (flatten f Y ++ L) A (flatten f X.reverse ++ S))
      (2*X.length+1) (2+s.length+6*(X.length+Y.length)+L.length+A.length+S.length) := by
  simpa only [Nat.cast_zero,Nat.zero_add] using
    split_from p f X Y 0 (by simpa only [Nat.zero_add] using hl)
      (by simpa only [Nat.zero_add] using hu) s L A S

theorem short_run (p : E) (n : ℕ) (hn : n ≤ 1) (s L A S : List ℝ) :
    Run p .enter (stack ((n:ℝ)::s) L A S) .ret (stack s L A S) 1
      (1+s.length+L.length+A.length+S.length) := by
  have he : (n:ℝ) ≤ 1 := by exact_mod_cast hn
  have h := atom (p := p) (i := .enter) (j := .ret)
    (stack [n] [] [] []) (stack [] [] [] []) (stack s L A S)
    (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ (by
      simp only [Rule.eval,rules,Tree.eval,weak_branch]
      split
      · rfl
      · rename_i h; exact (h he).elim)
  refine h.mono le_rfl ?_
  change (s.length+1)+L.length+A.length+S.length ≤ _
  omega

end
end Lumii.PlaneCut.Ram.TapeSort
