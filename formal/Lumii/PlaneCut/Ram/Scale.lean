import Lumii.PlaneCut.Ram.Scan

/-!
Compute the scheduling exponent by multiplying successive powers of the
ratio. The ratio's scalar code grows with the ratio, but its stack peak
does not.
-/

namespace Lumii.PlaneCut.Ram.Scale
noncomputable section
open Scan Device Control

private def literal : ℕ → Expr 15
  | 0 => .zero
  | n+1 => .add (literal n) .one

private theorem literal_length (n : ℕ) : (literal n).code.length = 1+2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [literal,Expr.code,List.length_append,List.length_cons,List.length_nil,ih]
      omega

private theorem literal_val (n : ℕ) (v : Fin 15 → ℝ) : (literal n).val v = (n : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [literal,Expr.val,ih,Nat.cast_succ]

private theorem literal_peak (n : ℕ) : (literal n).peak ≤ 2 := by
  induction n with
  | zero => decide
  | succ n ih => exact max_le ih (by decide)

private def init : List Ins := [.scalar .zero,.save 8,.scalar .one,.save 9]

private def testPower (b : ℕ) : List Ins :=
  [.scalar (.load 9),.scalar (.load 10),.scalar .mul,.save 9,
    .scalar (.load 9),.scalar (.load 5),.branch (b+8)]

private def finish (b : ℕ) : List Ins := [.jump (b+13)]

private def increment (b : ℕ) : List Ins :=
  [.scalar (.load 8),.scalar .one,.scalar .add,.save 8,.jump b]

def code (a ρ : ℕ) : List Ins :=
  let b := a+(6+2*ρ)
  init ++ ((literal ρ).code.map Op.scalar ++
    ([.save 10] ++ (testPower b ++ (finish b ++ increment b))))

theorem code_length (a ρ : ℕ) : (code a ρ).length = 19+2*ρ := by
  simp only [code,List.length_append,List.length_map,literal_length,init,testPower,finish,
    increment,List.length_cons,List.length_nil]
  omega

private structure Wired (M : Machine) (b : ℕ) : Prop where
  test : M.Fits b (testPower b)
  exit : M.Fits (b+7) (finish b)
  next : M.Fits (b+8) (increment b)

private def initial (v : Fin 15 → ℝ) : Fin 15 → ℝ :=
  Function.update (Function.update v 8 0) 9 1

private def regs (v : Fin 15 → ℝ) (i p r : ℝ) : Fin 15 → ℝ :=
  Function.update (Function.update (Function.update v 8 i) 9 p) 10 r

private theorem regs_low (v : Fin 15 → ℝ) (i p r : ℝ) (j : Fin 15) (hj : j.val < 8) :
    regs v i p r j = v j := by
  have h8 : j ≠ 8 := fun e => by subst j; exact (by decide : ¬ (8 : ℕ) < 8) hj
  have h9 : j ≠ 9 := fun e => by subst j; exact (by decide : ¬ (9 : ℕ) < 8) hj
  have h10 : j ≠ 10 := fun e => by subst j; exact (by decide : ¬ (10 : ℕ) < 8) hj
  simp only [regs,Function.update_of_ne h10,Function.update_of_ne h9,Function.update_of_ne h8]

private theorem regs_update8 (v : Fin 15 → ℝ) (i p r x : ℝ) :
    Function.update (regs v i p r) 8 x = regs v x p r := by
  funext j; fin_cases j <;> rfl

private theorem regs_update9 (v : Fin 15 → ℝ) (i p r x : ℝ) :
    Function.update (regs v i p r) 9 x = regs v i x r := by
  funext j; fin_cases j <;> rfl

private theorem zero (a : ℕ) (v : Fin 15 → ℝ) (s L : List ℝ) :
    act (.scalar .zero) (mem a v s L [] []) = mem (a+1) v (0::s) L [] [] := rfl

private theorem one (a : ℕ) (v : Fin 15 → ℝ) (s L : List ℝ) :
    act (.scalar .one) (mem a v s L [] []) = mem (a+1) v (1::s) L [] [] := rfl

private theorem mul (a : ℕ) (v : Fin 15 → ℝ) (s L : List ℝ) (x y : ℝ) :
    act (.scalar .mul) (mem a v (y::x::s) L [] []) =
      mem (a+1) v ((x*y)::s) L [] [] := rfl

private theorem branch (a b : ℕ) (v : Fin 15 → ℝ) (s L : List ℝ) (x y : ℝ) :
    act (.branch b) (mem a v (y::x::s) L [] []) =
      mem (if x ≤ y then b else a+1) v s L [] [] := rfl

private theorem jump (a b : ℕ) (v : Fin 15 → ℝ) (s L : List ℝ) :
    act (.jump b) (mem a v s L [] []) = mem b v s L [] [] := rfl

private theorem init_eq {M : Machine} {a : ℕ} (h : M.Fits a init)
    (v : Fin 15 → ℝ) (L : List ℝ) :
    M.step^[4] (mem a v [] L [] []) = mem (a+4) (initial v) [] L [] [] := by
  refine h.line rfl ?_
  simp only [init,Line,zero,one,save,pc,or_true,true_and,eq_self]
  rfl

private theorem literal_trip {M : Machine} {a ρ : ℕ}
    (h : M.Fits a ((literal ρ).code.map Op.scalar)) (v : Fin 15 → ℝ) (L : List ℝ) :
    Trip M.step Store.width (mem a v [] L [] []) (mem (a+(1+2*ρ)) v [(ρ : ℝ)] L [] [])
      (1+2*ρ) (40+L.length) := by
  let e := literal ρ
  have runPrefix (p : List (Inst 15)) (hp : p <+: e.code) (t : List ℝ)
      (ht : run v p [] = some t) :
      M.step^[p.length] (mem a v [] L [] []) = mem (a+p.length) v t L [] [] :=
    h.scalar (x := mem a v [] L [] []) rfl p hp t ht
  refine ⟨1+2*ρ,le_rfl,?_,?_⟩
  · have g := runPrefix e.code (List.prefix_refl _) _ (e.run_code v [])
    change M.step^[(literal ρ).code.length] (mem a v [] L [] []) =
      mem (a+(literal ρ).code.length) v [(literal ρ).val v] L [] [] at g
    simpa only [literal_length,literal_val] using g
  · intro j hj
    have hp := List.take_prefix j e.code
    obtain ⟨t,ht,hl⟩ := e.peak_spec v [] _ hp
    have g := runPrefix _ hp t ht
    have he : e.code.length = 1+2*ρ := literal_length ρ
    rw [List.length_take,he,min_eq_left hj] at g
    rw [g,mem_width,List.length_nil]
    have hb : e.peak ≤ 2 := literal_peak ρ
    simp only [List.length_nil,zero_add] at hl
    omega

private theorem Wired.test_eq {M : Machine} {b : ℕ} (h : Wired M b)
    (v : Fin 15 → ℝ) (i p r : ℝ) (L : List ℝ) :
    M.step^[7] (mem b (regs v i p r) [] L [] []) =
      mem (if p*r ≤ v 5 then b+8 else b+7) (regs v i (p*r) r) [] L [] [] := by
  refine h.test.line rfl ?_
  simp only [testPower,Line,load,mul,save,branch,pc,or_true,true_or,true_and,eq_self,
    regs_update9]
  rfl

private theorem Wired.increment_eq {M : Machine} {b : ℕ} (h : Wired M b)
    (v : Fin 15 → ℝ) (i p r : ℝ) (L : List ℝ) :
    M.step^[5] (mem (b+8) (regs v i p r) [] L [] []) =
      mem b (regs v (i+1) p r) [] L [] [] := by
  refine h.next.line rfl ?_
  simp only [increment,Line,load,one,Scan.add,save,jump,pc,or_true,true_or,true_and,eq_self]
  change mem b (Function.update (regs v i p r) 8 (i+1)) [] L [] [] = _
  rw [regs_update8]

private theorem Wired.finish_eq {M : Machine} {b : ℕ} (h : Wired M b) (v : Fin 15 → ℝ)
    (L : List ℝ) :
    M.step (mem (b+7) v [] L [] []) = mem (b+13) v [] L [] [] :=
  h.exit.single _ rfl

private theorem loop_trip {M : Machine} {b ρ : ℕ} (h : Wired M b) (hρ : 1 < ρ)
    (k : ℕ) (v : Fin 15 → ℝ) (hv : v 5 = (k : ℝ)) (L : List ℝ)
    (i j : ℕ) (hij : i+j = Nat.log ρ k) :
    Trip M.step Store.width (mem b (regs v i ((ρ : ℝ)^i) ρ) [] L [] [])
      (mem (b+13) (regs v (Nat.log ρ k) ((ρ : ℝ)^(Nat.log ρ k+1)) ρ) [] L [] [])
      (8+12*j) (40+L.length) := by
  induction j generalizing i with
  | zero =>
      rw [add_zero] at hij
      subst i
      have hn := Nat.lt_pow_succ_log_self hρ k
      have hr : (k : ℝ) < (ρ : ℝ)^(Nat.log ρ k+1) := by exact_mod_cast hn
      have g := h.test_eq v (Nat.log ρ k) ((ρ : ℝ)^(Nat.log ρ k)) ρ L
      rw [← pow_succ,hv,ite_eq_right (not_le.mpr hr)] at g
      have gt := M.trip_of_eq g
      have ht := M.trip_of_eq (i := 1)
        (h.finish_eq (regs v (Nat.log ρ k) ((ρ : ℝ)^(Nat.log ρ k+1)) ρ) L)
      apply (gt.join ht).mono
      · omega
      · simp only [mem_width,List.length_nil,add_zero,max_le_iff]; omega
  | succ j ih =>
      have hij' : i+1+j = Nat.log ρ k := by omega
      have hk : k ≠ 0 := by
        intro he
        simp only [he,Nat.log_zero_right] at hij
        omega
      have hn := (Nat.le_log_iff_pow_le hρ hk).mp (by omega : i+1 ≤ Nat.log ρ k)
      have hr : (ρ : ℝ)^(i+1) ≤ (k : ℝ) := by exact_mod_cast hn
      have g := h.test_eq v i ((ρ : ℝ)^i) ρ L
      rw [← pow_succ,hv,ite_eq_left hr] at g
      have g' := h.increment_eq v i ((ρ : ℝ)^(i+1)) ρ L
      rw [← Nat.cast_succ] at g'
      have gt := M.trip_of_eq g
      have ht := M.trip_of_eq g'
      apply ((gt.join ht).join (ih (i+1) hij')).mono
      · omega
      · simp only [mem_width,List.length_nil,add_zero,max_le_iff]; omega

theorem scale_trip {M : Machine} {a ρ : ℕ} (h : M.Fits a (code a ρ)) (hρ : 1 < ρ)
    (k : ℕ) (v : Fin 15 → ℝ) (hv : v 5 = (k : ℝ)) (L : List ℝ) :
    ∃ (w : Fin 15 → ℝ), (∀ j : Fin 15, j.val < 8 → w j = v j) ∧
      w 8 = (Nat.log ρ k : ℝ) ∧ w 10 = (ρ : ℝ) ∧
      Trip M.step Store.width (mem a v [] L [] []) (mem (a+(19+2*ρ)) w [] L [] [])
        (19+2*ρ+12*k) (40+L.length) := by
  let b := a+(6+2*ρ)
  change M.Fits a (init ++ ((literal ρ).code.map Op.scalar ++
    ([.save 10] ++ (testPower b ++ (finish b ++ increment b))))) at h
  have hinit := h.left
  have hlit := h.right.left
  have htail := h.right.right
  rw [List.length_map,literal_length] at htail
  have hx := M.trip_of_eq (init_eq hinit v L)
  have hy := literal_trip (a := a+4) hlit (initial v) L
  have hz : M.step (mem (a+4+(1+2*ρ)) (initial v) [(ρ : ℝ)] L [] []) =
      mem b (regs v 0 1 ρ) [] L [] [] := by
    rw [htail.left.single _ rfl,save]
    have hb : a+4+(1+2*ρ)+1 = b := by dsimp [b]; omega
    rw [hb]
    rfl
  have hloop : M.Fits b (testPower b ++ (finish b ++ increment b)) := by
    have g := htail.right
    change M.Fits (a+4+(1+2*ρ)+1) _ at g
    rw [show a+4+(1+2*ρ)+1 = b by dsimp [b]; omega] at g
    exact g
  have hw : Wired M b := ⟨hloop.left,hloop.right.left,hloop.right.right⟩
  have g := loop_trip hw hρ k v hv L 0 (Nat.log ρ k) (zero_add _)
  simp only [Nat.cast_zero,pow_zero] at g
  let w := regs v (Nat.log ρ k) ((ρ : ℝ)^(Nat.log ρ k+1)) ρ
  refine ⟨w,fun j hj => regs_low v _ _ _ j hj,rfl,rfl,?_⟩
  rw [show a+(19+2*ρ) = b+13 by dsimp [b]; omega]
  apply (((hx.join hy).join (M.trip_of_eq (i := 1) hz)).join g).mono
  · have hk := Nat.log_le_self ρ k
    omega
  · simp only [mem_width,List.length_nil,List.length_cons,add_zero,max_le_iff]; omega

end
end Lumii.PlaneCut.Ram.Scale
