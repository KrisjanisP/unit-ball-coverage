import Lumii.Driver.Header
import Lumii.Driver.Arithmetic
import Lumii.PlaneCut.Ram.Part.Choose

/-! Conditional execution based on the fixed-width header. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver
noncomputable section
variable {X A B H : Type} [Pack A] [Pack B] [Pack H]
  {a : X → A} {b : X → List B} {u v : X → H} {k : ℕ}

private def gate : Rule Bool :=
  ⟨1,0,0,0,.test (.weak .one (.load 0)) (.send true ⟨[],[],[],[]⟩)
    (.send false ⟨[],[],[],[]⟩)⟩

private theorem gate_eval (f : Bool) :
    gate.eval (ports f () () ()) = (f,ports () () () ()) := by
  have he : (Expr.weak .one (.load (0 : Fin 1))).yes ((ports f () () ()).inputs 1) ↔
      f = true := by
    rw [Expr.yes_weak]
    change (1:ℝ) ≤ (if f then 1 else 0) ↔ f = true
    cases f <;> simp
  rw [gate,Rule.eval,Tree.eval]
  split
  · rename_i h
    cases he.mp h
    rfl
  · rename_i h
    cases f
    · rfl
    · exact (h (he.mpr rfl)).elim

theorem Test.branch {p : X → Prop} [DecidablePred p]
    (ht : Test a p) (hu : Computes k a b u) (hv : Computes k a b v) :
    Computes k a b (fun x => if p x then u x else v x) := by
  let head x := ((b x).length : ℝ)
  let input x := (head x,a x)
  have i := Circuit.refl input
  have hh := header ((i.snd.trans ht.decide).pair i) b k
  have pre : Flow k (len b) (layout a b)
      (fun x s => (ports (Decidable.decide (p x)) () () ()).join (layout a b x s)) := by
    refine hh.congr (fun _ => rfl) ?_ ?_ <;> intros <;>
      simp [layout,frame,input,head,ports,Quad.join]
  obtain ⟨P,c,hP⟩ := hu
  obtain ⟨Q,d,hQ⟩ := hv
  refine pre.seq ⟨Part.choose gate P Q, 22+width A+width B+gate.size+c+d,fun x s => ?_⟩
  let state := layout a b x s
  let out := layout (fun x => if p x then u x else v x) b x s
  have hsub : (if Decidable.decide (p x) then P else Q).Runs
      ((ports () () () ()).join state) out ((c+d)*(len b x+1)^k)
      ((c+d)*(len b x+1)+s.length) := by
    by_cases h : p x
    · simp only [h,decide_true,↓reduceIte,out,layout]
      exact (hP x s).mono (Nat.mul_le_mul_right _ (by omega))
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
    · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte,out,layout]
      exact (hQ x s).mono (Nat.mul_le_mul_right _ (by omega))
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
  refine (Part.choose_run ⟨rfl,rfl,rfl,rfl⟩ (gate_eval (Decidable.decide (p x))) hsub).mono ?_ ?_
  · have h := Nat.le_mul_of_pos_right gate.size (show 0 < (len b x+1)^k by positivity)
    simp only [Nat.add_mul]
    omega
  · rw [Quad.join_size,ports_size,width_bool,width_unit]
    simp only [state,layout,frame,Quad.size,
      List.length_cons,List.length_append,words_length,rows_length,List.length_nil,len,
      Nat.add_mul,Nat.mul_succ]
    omega

end
end Lumii.Driver
