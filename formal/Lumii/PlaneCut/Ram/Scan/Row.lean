import Lumii.PlaneCut.Ram.Scan
import Lumii.PlaneCut.Ram.Device.Suffix

/-!
Every row is read from the tape, evaluated on top of two saved words,
and committed by a branch and individual word operations. No row or fee
is supplied to the program by the specification.
-/

namespace Lumii.PlaneCut.Ram.Scan
noncomputable section
open Input Direct Device Control

variable {M : Machine} {a : ℕ}
variable (c : Cell) (r : Row) (v : Fin 5 → ℝ) (e : ℝ) (L A P : List ℝ)

def flag (c : Cell) (r : Row) := Conflict.test.compute (Conflict.input c.expand r.key)

theorem Wired.bundle (h : Wired M a) :
    Trip M.step Store.width (mem (a+12) (Bundle.input c r) [1,e] L A P)
      (mem (a+5264) (Bundle.input c r) [r.pay c.expand.band.probe,flag c r,1,e] L A P)
      5252 (76+L.length+A.length+P.length) := by
  let x := mem (a+12) (Bundle.input c r) [1,e] L A P
  have he (p : List (Inst 15)) (hp : p <+: Bundle.code) (t : List ℝ)
      (ht : run (Bundle.input c r) p [] = some t) :
      M.step^[p.length] x = mem (a+12+p.length) (Bundle.input c r) (t ++ [1,e]) L A P :=
    h.body.scalar (x := x) rfl p hp _ (run_above _ _ _ _ [1,e] ht)
  refine ⟨5252,le_rfl,?_,?_⟩
  · have g := he _ (List.prefix_refl _) _ (Bundle.run_spec c r)
    rw [Bundle.code_length,Conflict.probe_eq] at g
    exact g
  · intro i hi
    have hp := List.take_prefix i Bundle.code
    obtain ⟨t,ht,hl⟩ := Bundle.prefix_spec (Bundle.input c r) _ hp
    have g := he _ hp _ ht
    rw [List.length_take,Bundle.code_length,min_eq_left hi] at g
    rw [g,mem_width,List.length_append,show [1,e].length = 2 from rfl]
    omega

private theorem guard_step (a : ℕ) (v : Fin 15 → ℝ) (fee ok e : ℝ) (L A P : List ℝ) :
    Line (mem (a+5264) v [fee,ok,1,e] L A P) (test a)
      (mem (if 1 ≤ ok then a+5269 else a+5266) v [e] L (fee::A) P) := by
  refine ⟨Or.inr rfl,Or.inl rfl,?_⟩
  change Store.mk _ _ _ (Function.update ![L,A,P] 1 (fee::A)) = _
  have h : Function.update ![L,A,P] 1 (fee::A) = ![L,fee::A,P] := by
    funext j; fin_cases j <;> rfl
  rw [h]; rfl

def loop (a : ℕ) (c : Cell) (v : Fin 5 → ℝ) (e : ℝ) (L A P : List ℝ) :=
  mem (a+1) (regs c v) [e] L A P

theorem Wired.row (h : Wired M a) :
    ∃ w, Trip M.step Store.width (loop a c v e (words r ++ L) A P)
      (if Conflict.check c.expand r.key then loop a c w e L ((words r).reverse ++ A) P
       else loop a c w (e+r.pay c.expand.band.probe) L A P)
      5278 (76+L.length+A.length+P.length) := by
  let fee := r.pay c.expand.band.probe
  have g := h.cond.line rfl (guard_step a (Bundle.input c r) fee (flag c r) e L A P)
  have head := ((M.trip_of_eq (h.fetch_eq c r v e L A P)).join
    (h.bundle c r e L A P)).join (M.trip_of_eq g)
  have hf : Conflict.check c.expand r.key = true ↔ 1 ≤ flag c r := by
    rw [Conflict.check,decide_eq_true_eq]; rfl
  by_cases hk : 1 ≤ flag c r
  · rw [ite_eq_left hk] at head
    refine ⟨Function.update (rowWords r) 0 fee,?_⟩
    rw [ite_eq_left (hf.mpr hk)]
    apply (head.join (M.trip_of_eq (h.keep_eq c r e L A P fee))).mono
    · rw [show (test a).length = 2 from rfl]
    · simp only [mem_width,List.length_append,words_length,List.length_cons,List.length_nil,
        test]; omega
  · rw [ite_eq_right hk] at head
    refine ⟨rowWords r,?_⟩
    rw [ite_eq_right (mt hf.mp hk)]
    apply (head.join (M.trip_of_eq (h.discard_eq e L A P (Bundle.input c r) fee))).mono
    · rw [show (test a).length = 2 from rfl]; decide
    · simp only [mem_width,List.length_append,words_length,List.length_cons,List.length_nil,
        test]; omega

end
end Lumii.PlaneCut.Ram.Scan
