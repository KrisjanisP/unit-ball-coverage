import Lumii.PlaneCut.Ram.TapeSort.Code

namespace Lumii.PlaneCut.Ram.TapeSort
noncomputable section
open Rewrite

variable {α : Type} {p : E} {f : α → Fin 6 → ℝ} {le : α → α → Bool}

private def mergeTarget (n m : ℕ) : Label × List ℝ :=
  if n = 0 then
    if m = 0 then (.unpack,[]) else (.second,[n,m])
  else
    if m = 0 then (.first,[n,m]) else (.both,[n,m])

/-- Dispatch reads only the two run lengths, even if an exhausted run
has unrelated words below it. -/
private theorem merge_dispatch (p : E) (n m : ℕ) (s L A S : List ℝ) :
    Run p .merge (stack ((n:ℝ)::(m:ℝ)::s) L A S)
      (mergeTarget n m).1 (stack ((mergeTarget n m).2 ++ s) L A S) 1
      (stack ((n:ℝ)::(m:ℝ)::s) L A S).size := by
  have hn : (n:ℝ) ≤ 0 ↔ n = 0 := by exact_mod_cast (Nat.le_zero : n ≤ 0 ↔ n = 0)
  have hm : (m:ℝ) ≤ 0 ↔ m = 0 := by exact_mod_cast (Nat.le_zero : m ≤ 0 ↔ m = 0)
  refine atom (stack [n,m] [] [] []) (stack (mergeTarget n m).2 [] [] [])
    (stack s L A S) (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ ?_
  simp only [Rule.eval,rules,Tree.eval,weak_branch]
  split
  · rename_i h
    change (n:ℝ) ≤ 0 at h
    rw [mergeTarget,ite_eq_left (hn.mp h)]
    split
    · rename_i h
      change (m:ℝ) ≤ 0 at h
      rw [ite_eq_left (hm.mp h)]
      rfl
    · rename_i h
      change ¬ (m:ℝ) ≤ 0 at h
      rw [ite_eq_right (h ∘ hm.mpr)]
      rfl
  · rename_i h
    change ¬ (n:ℝ) ≤ 0 at h
    rw [mergeTarget,ite_eq_right (h ∘ hn.mpr)]
    split
    · rename_i h
      change (m:ℝ) ≤ 0 at h
      rw [ite_eq_left (hm.mp h)]
      rfl
    · rename_i h
      change ¬ (m:ℝ) ≤ 0 at h
      rw [ite_eq_right (h ∘ hm.mpr)]
      rfl

private theorem dec_counter (n : ℕ) : ((n+1:ℕ):ℝ)-1 = (n:ℝ) := by
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

private theorem merge_first (p : E) (n m : ℕ) (x : α) (s L A S : List ℝ) :
    let src := stack (((n+1:ℕ):ℝ)::(m:ℝ)::s) L (List.ofFn (f x) ++ A) S
    Run p .first src .merge
      (stack ((n:ℝ)::(m:ℝ)::s) L A (List.ofFn (f x) ++ S)) 1 src.size := by
  refine atom (stack [(n+1:ℕ),m] [] (List.ofFn (f x)) [])
    (stack [n,m] [] [] (List.ofFn (f x))) (stack s L A S)
    (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ ?_
  simp only [Rule.eval,rules,Tree.eval]
  change (Label.merge,stack [((n+1:ℕ):ℝ)-1,m] [] [] (List.ofFn (f x))) = _
  rw [dec_counter]

private theorem merge_second (p : E) (n m : ℕ) (y : α) (s L A S : List ℝ) :
    let src := stack ((n:ℝ)::((m+1:ℕ):ℝ)::s) (List.ofFn (f y) ++ L) A S
    Run p .second src .merge
      (stack ((n:ℝ)::(m:ℝ)::s) L A (List.ofFn (f y) ++ S)) 1 src.size := by
  refine atom (stack [n,(m+1:ℕ)] (List.ofFn (f y)) [] [])
    (stack [n,m] [] [] (List.ofFn (f y))) (stack s L A S)
    (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ ?_
  simp only [Rule.eval,rules,Tree.eval]
  change (Label.merge,stack [n,((m+1:ℕ):ℝ)-1] [] [] (List.ofFn (f y))) = _
  rw [dec_counter]

private theorem comparator_value (p : E) (n m : ℝ) (x y : α) :
    (p.plug compareWires).val
      ((stack [n,m] (List.ofFn (f y)) (List.ofFn (f x)) []).inputs 14) =
    p.val (Fin.append (f x) (f y)) := by
  rw [Expr.val_plug]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem merge_both (hp : Computes p f le)
    (n m : ℕ) (x y : α) (s L A S : List ℝ) :
    let u := stack [(n+1:ℕ),(m+1:ℕ)] (List.ofFn (f y)) (List.ofFn (f x)) []
    let t := if le x y then stack [n,(m+1:ℕ)] (List.ofFn (f y)) [] (List.ofFn (f x))
      else stack [(n+1:ℕ),m] [] (List.ofFn (f x)) (List.ofFn (f y))
    let suffix := stack s L A S
    Run p .both (u.join suffix) .merge (t.join suffix) 1 (u.join suffix).size := by
  dsimp only
  refine atom _ _ _ (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ ?_
  have hc : 1 ≤ (p.plug compareWires).val
      ((stack [(n+1:ℕ),(m+1:ℕ)] (List.ofFn (f y)) (List.ofFn (f x)) []).inputs
        (2+6+6+0)) ↔ le x y = true := by
    change 1 ≤ (p.plug compareWires).val
      ((stack [(n+1:ℕ),(m+1:ℕ)] (List.ofFn (f y)) (List.ofFn (f x)) []).inputs 14) ↔ _
    rw [comparator_value]
    exact hp x y
  simp only [Rule.eval,rules,Tree.eval,hc]
  split
  · change (Label.merge,stack [((n+1:ℕ):ℝ)-1,(m+1:ℕ)]
      (List.ofFn (f y)) [] (List.ofFn (f x))) = _
    rw [dec_counter]
  · change (Label.merge,stack [(n+1:ℕ),((m+1:ℕ):ℝ)-1]
      [] (List.ofFn (f x)) (List.ofFn (f y))) = _
    rw [dec_counter]

private theorem flat_reverse_cons (x : α) (X : List α) (S : List ℝ) :
    flatten f (x::X).reverse ++ S = flatten f X.reverse ++ (List.ofFn (f x) ++ S) := by
  simp only [List.reverse_cons,flat_append,flat_cons,flat_nil,List.append_nil,List.append_assoc]

/-- Merge onto the auxiliary tape in reverse order, without touching any
of the caller's four suffixes. -/
theorem merge_run (hp : Computes p f le) (X Y : List α) (s L A S : List ℝ) :
    Run p .merge (stack ((X.length:ℝ)::(Y.length:ℝ)::s) (flatten f Y ++ L) (flatten f X ++ A) S)
      .unpack (stack s L A (flatten f (X.merge Y le).reverse ++ S))
      (2*(X.length+Y.length)+1) (2+s.length+6*(X.length+Y.length)+L.length+A.length+S.length) := by
  generalize hk : X.length + Y.length = k
  induction k using Nat.strong_induction_on generalizing X Y s L A S with
  | ind k ih =>
    subst k
    cases X with
    | nil =>
      cases Y with
      | nil =>
        have hd := merge_dispatch p 0 0 s L A S
        simp [mergeTarget] at hd
        simp only [List.nil_merge,List.reverse_nil,flat_nil,List.nil_append,List.length_nil,
          Nat.cast_zero,Nat.add_zero,Nat.mul_zero]
        refine hd.mono ?_ ?_
        · decide
        · simp only [stack_size,List.length_cons]
          omega
      | cons y Y =>
        have hd := merge_dispatch p 0 (Y.length+1) s (List.ofFn (f y) ++ (flatten f Y ++ L)) A S
        simp only [mergeTarget,ite_eq_right (Nat.add_one_ne_zero _)] at hd
        have hs := merge_second (f := f) p 0 Y.length y s (flatten f Y ++ L) A S
        have hr := ih (([] : List α).length+Y.length) (by simp only [List.length_cons]; omega)
          [] Y s L A (List.ofFn (f y) ++ S) rfl
        simp only [List.nil_merge,flat_nil,List.nil_append] at hr
        simp only [List.nil_merge,flat_reverse_cons,flat_nil,flat_cons,List.nil_append,List.append_assoc]
        refine ((hd.join hs).join hr).mono (by simp only [List.length_cons]; omega) ?_
        simp only [max_le_iff,stack_size, List.length_cons,List.length_nil,
          List.length_append,List.length_ofFn,flatten_length]
        omega
    | cons x X =>
      cases Y with
      | nil =>
        have hd := merge_dispatch p (X.length+1) 0 s L (List.ofFn (f x) ++ (flatten f X ++ A)) S
        simp only [mergeTarget,ite_eq_right (Nat.add_one_ne_zero _)] at hd
        have hs := merge_first (f := f) p X.length 0 x s L (flatten f X ++ A) S
        have hr := ih (X.length+([] : List α).length) (by simp only [List.length_cons]; omega)
          X [] s L A (List.ofFn (f x) ++ S) rfl
        simp only [List.merge_right,flat_nil,List.nil_append] at hr
        simp only [List.merge_right,flat_reverse_cons,flat_nil,flat_cons,List.nil_append,List.append_assoc]
        refine ((hd.join hs).join hr).mono (by simp only [List.length_cons]; omega) ?_
        simp only [max_le_iff,stack_size,List.length_cons,List.length_nil,
          List.length_append,List.length_ofFn,flatten_length]
        omega
      | cons y Y =>
        have hd := merge_dispatch p (X.length+1) (Y.length+1) s
          (List.ofFn (f y) ++ (flatten f Y ++ L)) (List.ofFn (f x) ++ (flatten f X ++ A)) S
        simp only [mergeTarget,ite_eq_right (Nat.add_one_ne_zero _),
          List.cons_append,List.nil_append] at hd
        have hb := merge_both hp X.length Y.length x y s (flatten f Y ++ L) (flatten f X ++ A) S
        dsimp only at hb
        rw [List.merge.eq_3]
        by_cases h : le x y = true
        · rw [ite_eq_left h] at hb ⊢
          have hr := ih (X.length+(y::Y).length) (by simp only [List.length_cons]; omega)
            X (y::Y) s L A (List.ofFn (f x) ++ S) rfl
          simp only [flat_cons,List.append_assoc] at hr
          simp only [flat_reverse_cons,flat_cons,List.append_assoc]
          refine ((hd.join hb).join hr).mono (by simp only [List.length_cons]; omega) ?_
          simp only [max_le_iff,Quad.size,Quad.join,stack,List.cons_append,
            List.nil_append,List.length_cons,List.length_append,List.length_ofFn,flatten_length]
          omega
        · rw [ite_eq_right h] at hb ⊢
          have hr := ih ((x::X).length+Y.length) (by simp only [List.length_cons]; omega)
            (x::X) Y s L A (List.ofFn (f y) ++ S) rfl
          simp only [flat_cons,List.append_assoc] at hr
          simp only [flat_reverse_cons,flat_cons,List.append_assoc]
          refine ((hd.join hb).join hr).mono (by simp only [List.length_cons]; omega) ?_
          simp only [max_le_iff,Quad.size,Quad.join,stack,List.cons_append,
            List.nil_append,List.length_cons,List.length_append,List.length_ofFn,flatten_length]
          omega

end
end Lumii.PlaneCut.Ram.TapeSort
