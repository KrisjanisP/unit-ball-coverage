import Lumii.Driver.PrimitiveOps

/-!
The read prefix consumes exactly the words listed by `Bank.addresses`.
Its accesses are bounded by the initial tops. The final write uses the
post-state bound, including when it reuses a cell just read.
-/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver.Addressed.Primitive
noncomputable section

private def Executes (b : ℕ) (c : Block) (f : File) (y : State) : Prop :=
  c.Safe b f ∧ ∃ tmp addr, c.eval f = (y.pc,input y tmp addr)

private theorem exec {b : ℕ} {op : Atom} {c : Block} {f : File} {y : State}
    (hf : f.Fits b) (hs : op.Safe b f) (h : Executes b c (op.act f) y) :
    Executes b (.exec op c) f y :=
  ⟨⟨hf,hs,h.1⟩,h.2⟩

private theorem branch {b : ℕ} {t : Test} {yes no : Block} {f : File} {y : State} :
    Executes b (.branch t yes no) f y ↔
      if t.run f then Executes b yes f y else Executes b no f y := by
  unfold Executes
  simp only [Block.Safe,Block.eval]
  split <;> rfl

private theorem jump (x : State) (tmp : Fin 4 → ℝ) (addr pc : ℕ) {b : ℕ} (hx : x.Fits b) :
    Executes b (.jump pc) (input x tmp addr) {x with pc := pc} :=
  ⟨hx,tmp,addr,rfl⟩

private def popped (x : State) (a : Lane) (k : ℕ) : State :=
  {x with bank := x.bank.pop a k}

private theorem popped_fits {x : State} {b : ℕ} (hx : x.Fits b) (a : Lane) (k : ℕ) :
    (popped x a k).Fits b := by
  intro j
  by_cases h : j = a
  · subst j
    simp only [popped,Bank.pop,Function.update_self]
    exact (Nat.sub_le _ _).trans (hx a)
  · simpa only [popped,Bank.pop,Function.update_of_ne h] using hx j

private theorem readWord_spec (x : State) (tmp : Fin 4 → ℝ) (addr : ℕ) (a : Lane)
    (i : Fin 4) (c : Block) (y : State) {b : ℕ} (hx : x.Fits b) (hp : 0 < x.bank.top a)
    (h : Executes b c (input (popped x a 1)
      (Function.update tmp i (x.bank.mem (cell a (x.bank.top a - 1))))
      (cell a (x.bank.top a - 1))) y) :
    Executes b (readWord a i c) (input x tmp addr) y := by
  have hf := popped_fits hx a 1
  unfold readWord
  refine exec hx hp (exec hf trivial (exec hf trivial (exec hf ?_ ?_)))
  · simp only [Atom.Safe,Atom.act,input,Function.update_self]
    exact cell_lt a ((Nat.sub_lt hp Nat.one_pos).trans_le (hx a))
  · simpa only [Atom.act,input,Function.update_self,popped,Bank.pop,cell] using h

private def args (tmp : Fin 4 → ℝ) (k : ℕ) : List ℝ :=
  (List.range k).map (fun i => tmp (Fin.ofNat 4 i))

private theorem args_succ (tmp : Fin 4 → ℝ) {k : ℕ} (hk : k < 4) (v : ℝ) :
    args (Function.update tmp (Fin.ofNat 4 k) v) (k+1) = args tmp k ++ [v] := by
  simp only [args,List.range_succ,List.map_append,List.map_cons,List.map_nil,
    Function.update_self]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hjk := List.mem_range.mp hj
  apply Function.update_of_ne
  simp only [ne_eq,Fin.ext_iff,Fin.val_ofNat,Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt (hjk.trans hk)]
  exact hjk.ne

private theorem fetch_spec (x : State) (tmp : Fin 4 → ℝ) (addr : ℕ) (a : Lane)
    (k : ℕ) (c : Block) (y : State) {b : ℕ} (hx : x.Fits b) (hk : k ≤ x.bank.top a)
    (hb : k ≤ 4)
    (h : ∀ t d, args t k = (x.bank.addresses a k).map x.bank.mem →
      Executes b c (input (popped x a k) t d) y) :
    Executes b (fetch a k c) (input x tmp addr) y := by
  induction k generalizing c with
  | zero =>
    have he : popped x a 0 = x := by simp [popped,Bank.pop]
    simpa only [he,fetch] using h tmp addr rfl
  | succ k ih =>
    rw [fetch]
    apply ih _ (by omega) (by omega)
    intro t d ht
    apply readWord_spec _ _ _ _ _ _ _ (popped_fits hx a k)
    · simp only [popped,Bank.pop,Function.update_self]
      omega
    · have he : popped (popped x a k) a 1 = popped x a (k+1) := by
        simp only [popped,Bank.pop,Function.update_self,Function.update_idem,Nat.sub_sub]
      rw [he]
      apply h
      rw [args_succ t hb,ht]
      simp only [Bank.addresses,List.range_succ,List.map_append,List.map_cons,List.map_nil,
        popped,Bank.pop,Function.update_self,Nat.sub_sub,Nat.add_comm 1 k]

private def pushed (x : State) (pc : ℕ) (a : Lane) (v : ℝ) : State :=
  ⟨pc,x.reg,x.bank.push (some (a,v))⟩

private theorem pushWord_spec (x : State) (tmp : Fin 4 → ℝ) (addr : ℕ) (a : Lane)
    (i : Fin 4) (pc : ℕ) {b : ℕ} (hx : x.Fits b) (hy : (pushed x pc a (tmp i)).Fits b) :
    Executes b (pushWord a i pc) (input x tmp addr) (pushed x pc a (tmp i)) := by
  have lt : x.bank.top a < b := by
    apply Nat.lt_of_succ_le
    simpa only [pushed,Bank.push,Function.update_self] using hy a
  unfold pushWord
  refine exec hx trivial (exec hx trivial (exec hx (cell_lt a lt) (exec hx trivial ?_)))
  exact ⟨hy,tmp,cell a (x.bank.top a),rfl⟩

private theorem result_spec (x : State) (tmp : Fin 4 → ℝ) (addr : ℕ) (op : Atom) (v : ℝ)
    {b : ℕ} (hx : x.Fits b) (hy : (pushed x (x.pc+1) none v).Fits b)
    (hs : op.Safe b (input x tmp addr))
    (he : op.act (input x tmp addr) = input x (Function.update tmp 0 v) addr) :
    Executes b (result x.pc op) (input x tmp addr) (pushed x (x.pc+1) none v) := by
  unfold result
  refine exec hx hs ?_
  rw [he]
  have h := pushWord_spec x (Function.update tmp 0 v) addr none 0 (x.pc+1) hx
  rw [Function.update_self] at h
  exact h hy

private def post (x : State) (c : Change) : State :=
  ⟨c.pc,c.reg,x.bank.push c.out⟩

private theorem finish_spec (op : Ins) (x : State) (t : Fin 4 → ℝ) (d : ℕ) {b : ℕ}
    (hx : x.Fits b)
    (hy : (post x (evaluate op x.pc x.reg (args t (need op)))).Fits b) :
    Executes b (finishOp x.pc op) (input x t d)
      (post x (evaluate op x.pc x.reg (args t (need op)))) := by
  cases op with
  | scalar i =>
    cases i with
    | load i => exact result_spec x t d (.load i) (x.reg i) hx hy trivial rfl
    | zero => exact result_spec x t d .zero 0 hx hy trivial rfl
    | one => exact result_spec x t d .one 1 hx hy trivial rfl
    | add => exact result_spec x t d .add (t 1 + t 0) hx hy trivial rfl
    | sub => exact result_spec x t d .sub (t 1 - t 0) hx hy trivial rfl
    | mul => exact result_spec x t d .mul (t 1 * t 0) hx hy trivial rfl
    | div =>
      change (pushed x (x.pc+1) none (if t 0 = 0 then 0 else t 1 / t 0)).Fits b at hy
      change Executes b (.branch .zero (result x.pc .zero) (result x.pc .div))
        (input x t d) (pushed x (x.pc+1) none (if t 0 = 0 then 0 else t 1 / t 0))
      simp only [branch,Test.run,input,decide_eq_true_eq]
      by_cases h : t 0 = 0 <;> simp only [h,↓reduceIte] at hy ⊢
      · exact result_spec x t d .zero 0 hx hy trivial rfl
      · exact result_spec x t d .div (t 1 / t 0) hx hy h rfl
    | root =>
      change (pushed x (x.pc+1) none (if t 0 < 0 then 0 else Real.sqrt (t 0))).Fits b at hy
      change Executes b (.branch .negative (result x.pc .zero) (result x.pc .root))
        (input x t d) (pushed x (x.pc+1) none (if t 0 < 0 then 0 else Real.sqrt (t 0)))
      simp only [branch,Test.run,input,decide_eq_true_eq]
      by_cases h : t 0 < 0 <;> simp only [h,↓reduceIte] at hy ⊢
      · exact result_spec x t d .zero 0 hx hy trivial rfl
      · exact result_spec x t d .root (Real.sqrt (t 0)) hx hy (le_of_not_gt h) rfl
    | le =>
      change (pushed x (x.pc+1) none (if t 3 ≤ t 2 then t 1 else t 0)).Fits b at hy
      change Executes b (.branch (.le 3 2) (pushWord none 1 (x.pc+1)) (pushWord none 0 (x.pc+1)))
        (input x t d) (pushed x (x.pc+1) none (if t 3 ≤ t 2 then t 1 else t 0))
      simp only [branch,Test.run,input,decide_eq_true_eq]
      by_cases h : t 3 ≤ t 2 <;> simp only [h,↓reduceIte] at hy ⊢
      · exact pushWord_spec x t d none 1 (x.pc+1) hx hy
      · exact pushWord_spec x t d none 0 (x.pc+1) hx hy
  | save i =>
    exact exec (op := .save i) hx trivial
      (jump {x with reg := Function.update x.reg i (t 0)} t d (x.pc+1) hx)
  | push a => exact pushWord_spec x t d (some a) 0 (x.pc+1) hx hy
  | pop a j => exact pushWord_spec x t d none 0 (x.pc+1) hx hy
  | branch j =>
    change Executes b (.branch (.le 1 0) (.jump j) (.jump (x.pc+1)))
      (input x t d) {x with pc := if t 1 ≤ t 0 then j else x.pc+1}
    simp only [branch,Test.run,input,decide_eq_true_eq]
    by_cases h : t 1 ≤ t 0 <;> simp only [h,↓reduceIte]
    · exact jump x t d j hx
    · exact jump x t d (x.pc+1) hx
  | jump j => exact jump x t d j hx

private theorem underflow (op : Ins) (x : State) (h : x.bank.top (src op) < need op) :
    (act op x).next = {x with pc := fallback x.pc op} := by
  have he : evaluate op x.pc x.reg [] = ⟨fallback x.pc op,x.reg,none⟩ := by
    cases op
    case' scalar i => cases i
    all_goals first | rfl | simp [need] at h
  have hc : count op (x.bank.top (src op)) = 0 := ite_eq_right (not_le.mpr h)
  have hr : ((x.bank.addresses (src op) 0).map x.bank.mem) = [] := rfl
  simp only [act,hc,hr,he]
  simp [Bank.push,Bank.pop,Bank.write]

/-- Every instruction, including a stalled or branching underflow, produces
the exact addressed state. Only the scratch registers may be different. -/
theorem emit_correct (op : Ins) (x : State) (tmp : Fin 4 → ℝ) (addr : ℕ) {b : ℕ}
    (hx : x.Fits b) (hy : (act op x).next.Fits b) :
    (emit x.pc op).Safe b (input x tmp addr) ∧
      ∃ tmp' addr', (emit x.pc op).eval (input x tmp addr) =
        ((act op x).next.pc,input (act op x).next tmp' addr') := by
  change Executes b (emit x.pc op) (input x tmp addr) (act op x).next
  rw [emit,branch]
  change (if decide (x.bank.top (src op) < need op) then _ else _)
  split
  · rename_i h
    rw [underflow op x (of_decide_eq_true h)]
    exact jump x tmp addr (fallback x.pc op) hx
  · rename_i h
    have hk : need op ≤ x.bank.top (src op) := by simpa using h
    refine fetch_spec x tmp addr (src op) (need op) _ _ hx hk (Nat.le_of_lt_succ (need_lt op)) ?_
    intro t d ht
    have hc : count op (x.bank.top (src op)) = need op := ite_eq_left hk
    have he : (act op x).next = post (popped x (src op) (need op))
        (evaluate op x.pc x.reg (args t (need op))) := by
      rw [ht]
      simp only [act,hc,post,popped]
    rw [he] at hy ⊢
    exact finish_spec op _ t d (popped_fits hx (src op) (need op)) hy

end
end Lumii.Driver.Addressed.Primitive
