import Lumii.PlaneCut.Control.Banks

/-!
Sequential execution of the two row passes in the separate stack layout.
The numerical program needs no key lookup and stores a row exactly once
in the two moving stacks. Suspended parents have their own storage.
-/

namespace Lumii.PlaneCut.Control.Banks
noncomputable section
open Input Direct Ram

variable (c : Cell) (S : List Frame)

private theorem run_rows (A L : List Row) (e : ℝ) :
    let q := Block.classify c.expand L
    advance^[5253*L.length] (load c A L e S) =
        load c (q.1.reverse ++ A) [] (e+q.2) S ∧
      ∀ i ≤ 5253*L.length, (advance^[i] (load c A L e S)).width ≤
        71+5*(A.length+L.length)+saved S := by
  induction L generalizing A e with
  | nil =>
    simp only [Block.classify,List.length_nil,mul_zero,Function.iterate_zero_apply,List.reverse_nil,
      List.nil_append,add_zero,true_and,Nat.le_zero]
    rintro _ rfl
    rw [Function.iterate_zero_apply,load_width,List.length_nil]; omega
  | cons r L ih =>
    have h := read_spec c A r L e S
    rw [List.length_cons,Nat.mul_succ,Function.iterate_add_apply,h.1]
    constructor
    · rw [Block.classify]
      by_cases hr : Conflict.check c.expand r.key = true
      · simp only [hr,↓reduceIte,List.reverse_cons,List.append_assoc,List.singleton_append]
        exact (ih (r::A) e).1
      · simp only [hr,Bool.false_eq_true,↓reduceIte,← add_assoc e]
        exact (ih A _).1
    · intro i hi
      rcases lt_or_ge i 5253 with hlt | hge
      · exact (h.2 i (by omega)).2.2.2.2.2
      rw [← Nat.sub_add_cancel hge,Function.iterate_add_apply,h.1]
      have hm : i-5253 ≤ 5253*L.length := by omega
      split
      · apply ((ih (r::A) e).2 _ hm).trans; rw [List.length_cons]; omega
      · apply ((ih A _).2 _ hm).trans; omega

private theorem rewind (A L : List Row) (e : ℝ) :
    restore^[A.length] (load c A L e S) = load c [] (A.reverse ++ L) e S ∧
      ∀ i ≤ A.length, (restore^[i] (load c A L e S)).width =
        17+5*(A.length+L.length)+saved S := by
  induction A generalizing L with
  | nil =>
    simp only [List.length_nil,Function.iterate_zero_apply,List.reverse_nil,List.nil_append,
      true_and,Nat.le_zero]
    rintro _ rfl; rw [Function.iterate_zero_apply,load_width]; rfl
  | cons r A ih =>
    rw [List.length_cons,Function.iterate_succ_apply,restore_spec,List.reverse_cons,
      List.append_assoc,List.singleton_append]
    refine ⟨(ih _).1,?_⟩
    rintro (_|i) hi
    · rw [Function.iterate_zero_apply,load_width,List.length_cons]
    · rw [Function.iterate_succ_apply,restore_spec,(ih _).2 i (by omega),List.length_cons]
      omega

/-- In the first pass execute 5252 scalar instructions and one commit
per input row. In the second pass move one record per retained row. -/
theorem scan_spec (D : Block) :
    let k := D.data.length
    let q := D.scan c.expand
    let init := load c [] D.data 0 S
    let mid := advance^[5253*k] init
    let m := q.1.data.length
    restore^[m] mid = load c [] q.1.data q.2 S ∧
      5253*k+m ≤ 5254*k ∧
      (∀ i ≤ 5253*k, (advance^[i] init).width ≤ 71+5*k+saved S) ∧
      (∀ i ≤ m, (restore^[i] mid).width ≤ 17+5*k+saved S) := by
  let q := D.scan c.expand
  let init := load c [] D.data 0 S
  let k := D.data.length
  let m := q.1.data.length
  have hl : m ≤ k := (Block.retained c.expand D).length_le
  obtain ⟨he,hp⟩ := run_rows c S [] D.data 0
  simp only [List.append_nil,List.length_nil,zero_add] at he hp
  have eq : advance^[5253*k] init = load c q.1.data.reverse [] q.2 S := he
  obtain ⟨hr,hw⟩ := rewind c S q.1.data.reverse [] q.2
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,List.length_nil,add_zero] at hr hw
  dsimp only
  rw [eq]
  refine ⟨hr,by change 5253*k + m ≤ 5254*k; omega,hp,?_⟩
  intro i hi
  apply (hw i hi).le.trans
  change 17+5*m+saved S ≤ 17+5*k+saved S
  omega

end
end Lumii.PlaneCut.Control.Banks
