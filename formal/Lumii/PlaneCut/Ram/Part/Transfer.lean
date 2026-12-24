import Lumii.PlaneCut.Ram.Part.Loop

/-!
Counted passes over fixed-width records. Each step reads the input lanes
and prepends to disjoint output lanes, possibly replicating a record.
The reserve accounts for the simultaneous input and output words.
-/

namespace Lumii.PlaneCut.Ram
noncomputable section
open Rewrite

variable {α : Type}

namespace Rewrite.Quad

def batch (f : α → Stacks) (L : List α) : Stacks :=
  ⟨L.flatMap (fun x => (f x).data),L.flatMap (fun x => (f x).left),
    L.flatMap (fun x => (f x).right),L.flatMap (fun x => (f x).aux)⟩

theorem join_assoc (x y s : Stacks) : (x.join y).join s = x.join (y.join s) := by
  simp only [join,List.append_assoc]

theorem join_size (x y : Stacks) : (x.join y).size = x.size+y.size := by
  simp only [size,join,List.length_append]; omega

theorem batch_cons (f : α → Stacks) (a : α) (L : List α) :
    batch f (a::L) = (f a).join (batch f L) := rfl

theorem batch_reverse_cons (f : α → Stacks) (a : α) (L : List α) :
    batch f (a::L).reverse = (batch f L.reverse).join (f a) := by
  simp only [batch,join,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

theorem batch_swap {f : α → Stacks} {v : Stacks}
    (h : ∀ a, v.join (f a) = (f a).join v) (L : List α) :
    v.join (batch f L) = (batch f L).join v := by
  induction L with
  | nil => simp [join,batch]
  | cons a L ih => rw [batch_cons,← join_assoc,h,join_assoc,ih,join_assoc]

end Rewrite.Quad

namespace Part
open Rewrite.Quad

/-- Local specification for a pass. Commutation is a convenient algebraic
way to state that unread and produced fields use disjoint stacks. -/
structure Moves (r : Rule Unit) (f g : α → Stacks) : Prop where
  swap : ∀ x y, (g x).join (f y) = (f y).join (g x)
  fields : ∀ n x, r.matchesInput (counted n (f x))
  action : ∀ n x, r.eval (counted n (f x)) = ((),counted n (g x))

def pass (r : Rule Unit) := (line r).times

theorem pass_run {r : Rule Unit} {f g : α → Stacks} (h : Moves r f g)
    (X : List α) (s : Stacks) :
    (pass r).Runs (counted X.length ((batch f X).join s)) ((batch g X.reverse).join s)
      ((pass r).size*(X.length+1))
      (21+(batch f X).size+(batch g X.reverse).size+s.size+(pass r).size) := by
  have hl : (pass r).size = countGate.size+(line r).size := rfl
  induction X generalizing s with
  | nil =>
    have h₀ : (batch f []).join s = s := rfl
    have h₁ : (batch g []).join s = s := rfl
    rw [h₀,List.reverse_nil,h₁,List.length_nil,Nat.zero_add,Nat.mul_one]
    exact (zero_times (line r) s).mono (by omega) (by omega)
  | cons a X ih =>
    have body := line_run r (counted X.length (f a)) (counted X.length (g a))
      ((batch f X).join s) (h.fields _ _) (h.action _ _)
    have hj (n : ℕ) (u v : Stacks) : (counted n u).join v = counted n (u.join v) := rfl
    rw [hj,hj,← join_assoc (g a),batch_swap (h.swap a),join_assoc (batch f X)] at body
    have ht := ih ((g a).join s)
    rw [List.length_cons,batch_cons,batch_reverse_cons,join_assoc,join_assoc]
    refine (succ_times X.length body ht).mono ?_ ?_
    · rw [Nat.mul_succ (pass r).size (X.length+1)]
      omega
    · simp only [counted_size,join_size,max_le_iff]; omega

end Part
end
end Lumii.PlaneCut.Ram
