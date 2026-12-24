import Lumii.Driver.Build.Header
import Lumii.Driver.Build.Arithmetic
import Lumii.PlaneCut.Ram.Part.Choose

/-! Conditional execution of specified commands based on a header guard. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver.Build

variable {X A B D : Type} [Pack A] [Pack B] [Pack D]

private def branchGate : Rule Bool :=
  ⟨1,0,0,0,.test (.weak .one (.load 0)) (.send true ⟨[],[],[],[]⟩)
    (.send false ⟨[],[],[],[]⟩)⟩

private theorem branchGate_eval (f : Bool) :
    branchGate.eval (ports f () () ()) = (f,ports () () () ()) := by
  have he : (Expr.weak .one (.load (0 : Fin 1))).yes ((ports f () () ()).inputs 1) ↔
      f = true := by
    rw [Expr.yes_weak]
    change (1:ℝ) ≤ (if f then 1 else 0) ↔ f = true
    cases f <;> simp
  rw [branchGate,Rule.eval,Tree.eval]
  split
  · rename_i h
    cases he.mp h
    rfl
  · rename_i h
    cases f
    · rfl
    · exact (h (he.mpr rfl)).elim

private def Guard.branchNet (g : Guard A) : Net (ℝ × A) (Bool × (ℝ × A)) :=
  let i := Net.refl (ℝ × A)
  (i.snd.trans g.decide).pair i

def Guard.branch (g : Guard A) (p q : Cmd A B) : Cmd A B :=
  ⟨g.branchNet.header.seq (Part.choose branchGate p.part q.part)⟩

theorem Guard.Rep.branch {g : Guard A} {p q : Cmd A B} {a : X → A} {L : X → List D}
    {u v : X → B} {k : ℕ} {test : X → Prop} [DecidablePred test]
    (ht : g.Rep a test) (hu : p.Rep k a L u) (hv : q.Rep k a L v) :
    (g.branch p q).Rep k a L (fun x => if test x then u x else v x) := by
  let input x := ((len L x : ℝ),a x)
  have i := Net.Rep.refl input
  have hflag : g.branchNet.Rep input (fun x => (Decidable.decide (test x),input x)) :=
    (i.snd.trans ht.decide).pair i
  have pre : Executes k (len L) (layout a L)
      (fun x s => (ports (Decidable.decide (test x)) () () ()).join (layout a L x s))
      g.branchNet.header := by
    refine (hflag.header L k).congr (fun _ => rfl) ?_ ?_ <;> intros <;>
      simp [layout,frame,input,len,ports,Quad.join]
  obtain ⟨c,hP⟩ := hu.executes
  obtain ⟨d,hQ⟩ := hv.executes
  refine pre.seq ⟨22+width A+width D+branchGate.size+c+d,fun x s => ?_⟩
  let state := layout a L x s
  let out := layout (fun x => if test x then u x else v x) L x s
  have hsub : (if Decidable.decide (test x) then p.part else q.part).Runs
      ((ports () () () ()).join state) out ((c+d)*(len L x+1)^k)
      ((c+d)*(len L x+1)+s.length) := by
    by_cases h : test x
    · simp only [h,decide_true,↓reduceIte,out,layout]
      exact (hP x s).mono (Nat.mul_le_mul_right _ (by omega))
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
    · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte,out,layout]
      exact (hQ x s).mono (Nat.mul_le_mul_right _ (by omega))
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
  refine (Part.choose_run ⟨rfl,rfl,rfl,rfl⟩
    (branchGate_eval (Decidable.decide (test x))) hsub).mono ?_ ?_
  · have h := Nat.le_mul_of_pos_right branchGate.size (show 0 < (len L x+1)^k by positivity)
    simp only [Nat.add_mul]
    omega
  · rw [Quad.join_size,ports_size,width_bool,width_unit]
    simp only [state,layout,frame,Quad.size,
      List.length_cons,List.length_append,words_length,rows_length,List.length_nil,len,
      Nat.add_mul,Nat.mul_succ]
    omega

end Lumii.Driver.Build
