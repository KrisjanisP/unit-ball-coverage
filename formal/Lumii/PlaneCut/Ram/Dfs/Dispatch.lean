import Lumii.PlaneCut.Ram.Dfs.ABI

/-!
The call dispatcher detects depth zero before touching the tapes.
Otherwise it counts rows while reversing tape 0 into tape 1, restores
their order, and compares the count with the reduced threshold.
-/

namespace Lumii.PlaneCut.Ram.Dfs
noncomputable section
open Input Direct Device Control Scan

private def guardCode (l : Labels) : List Ins :=
  [.scalar (.load 10),.scalar .zero,.branch l.leaf]

private def countCode (a : ℕ) : List Ins :=
  [.pop 0 (a+18),.push 1,.pop 0 (a+18),.push 1,.pop 0 (a+18),.push 1,
   .pop 0 (a+18),.push 1,.pop 0 (a+18),.push 1,
   .scalar (.load 13),.scalar .one,.scalar .add,.save 13,.jump (a+3)]

private def restoreCode (a : ℕ) : List Ins := [.pop 1 (a+21),.push 0,.jump (a+18)]

private def reduceCode (l : Labels) : List Ins :=
  [.scalar (.load 10),.scalar .one,.scalar .sub,.save 10,
   .scalar (.load 11),.scalar (.load 14),.scalar .div,.save 11,
   .scalar (.load 13),.scalar .zero,.save 13,.scalar (.load 11),.branch l.call]

def dispatch (l : Labels) : List Ins :=
  guardCode l ++ (countCode l.call ++ (restoreCode l.call ++ (reduceCode l ++ [.jump l.split])))

theorem dispatch_length (l : Labels) : (dispatch l).length = 35 := rfl

private structure Wired (M : Machine) (l : Labels) : Prop where
  guard : M.Fits l.call (guardCode l)
  count : M.Fits (l.call+3) (countCode l.call)
  restore : M.Fits (l.call+18) (restoreCode l.call)
  reduce : M.Fits (l.call+21) (reduceCode l)
  split : M.Fits (l.call+34) [.jump l.split]

variable {M : Machine} {l : Labels}

private theorem wired (h : M.Fits l.call (dispatch l)) : Wired M l := by
  unfold dispatch at h
  exact ⟨h.left,h.right.left,h.right.right.left,h.right.right.right.left,
    h.right.right.right.right⟩

private theorem guard_eq (h : Wired M l) (v : Fin 15 → ℝ) (s L A P : List ℝ) :
    M.step^[3] (mem l.call v s L A P) =
      mem (if v 10 ≤ 0 then l.leaf else l.call+3) v s L A P := by
  refine h.guard.line rfl ?_
  simp only [guardCode,Line,load,zero,branch,pc,or_true,true_or,true_and,eq_self]

theorem leaf_trip (h : M.Fits l.call (dispatch l))
    (ρ : ℕ) (D : Block) (c : Cell) (d b : ℝ) (r : Answer) (S : List ℝ) :
    Trip M.step Store.width (entry l.call ρ 0 D c d b r S)
      (entry l.leaf ρ 0 D c d b r S) 3 (50+5*D.data.length+S.length) := by
  have he := guard_eq (wired h) (arg c ρ 0 d b) (ans r) (flatten rowWords D.data) [] S
  have hz : arg c ρ 0 d b 10 ≤ 0 := le_refl 0
  rw [ite_eq_left hz] at he
  have he' : M.step^[3] (entry l.call ρ 0 D c d b r S) = entry l.leaf ρ 0 D c d b r S := he
  apply (M.trip_of_eq he').mono le_rfl
  rw [entry_width]; omega

private def counted (v : Fin 15 → ℝ) (i : ℕ) := Function.update v 13 (i : ℝ)

private theorem counted_succ (v : Fin 15 → ℝ) (i : ℕ) :
    Function.update (counted v i) 13 ((i : ℝ) + 1) = counted v (i+1) := by
  rw [counted, Function.update_idem, counted, Nat.cast_add, Nat.cast_one]

private theorem count_row_eq (h : Wired M l) (v : Fin 15 → ℝ) (i : ℕ) (r : Row)
    (s L A P : List ℝ) :
    M.step^[15] (mem (l.call+3) (counted v i) s (words r ++ L) A P) =
      mem (l.call+3) (counted v (i+1)) s L ((words r).reverse ++ A) P := by
  refine h.count.line rfl ?_
  simp only [countCode,words,List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append,
    List.reverse_cons,List.reverse_nil,Line,pop0,push1,load,one,Scan.add,save,jump,
    pc,or_true,true_or,true_and,eq_self]
  have hi : counted v i 13 = (i : ℝ) := Function.update_self ..
  rw [hi,counted_succ]

private theorem count_trip (h : Wired M l) (v : Fin 15 → ℝ) (i : ℕ) (R : List Row)
    (s A P : List ℝ) :
    Trip M.step Store.width
      (mem (l.call+3) (counted v i) s (flatten rowWords R) A P)
      (mem (l.call+18) (counted v (i+R.length)) s [] ((flatten rowWords R).reverse ++ A) P)
      (15*R.length+1) (35+s.length+5*R.length+A.length+P.length) := by
  induction R generalizing i A with
  | nil =>
    have hf : M.Fits (l.call+3) ([.pop 0 (l.call+18)] ++ (countCode l.call).tail) := h.count
    have he : M.step^[1] (mem (l.call+3) (counted v i) s [] A P) =
        mem (l.call+18) (counted v i) s [] A P := hf.left.single _ rfl
    apply (M.trip_of_eq he).mono (by simp)
    simp only [mem_width,List.length_nil]; omega
  | cons r R ih =>
    have hr : flatten rowWords (r::R) = words r ++ flatten rowWords R := rfl
    rw [hr,List.reverse_append,List.append_assoc,List.length_cons]
    have hi : i+R.length+1 = i+1+R.length := by omega
    rw [← Nat.add_assoc,hi]
    apply ((M.trip_of_eq (count_row_eq h v i r s (flatten rowWords R) A P)).join
      (ih (i+1) ((words r).reverse ++ A))).mono
    · omega
    · rw [max_le_iff,mem_width]
      simp only [List.length_append,List.length_reverse,words_length,flatten_length]
      omega

private theorem div_act (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) (x y : ℝ)
    (hy : y ≠ 0) :
    act (.scalar .div) (mem a v (y::x::s) L A P) = mem (a+1) v (x/y::s) L A P := by
  have he : act (.scalar .div) (mem a v (y::x::s) L A P) =
      mem (a+1) v ((if y = 0 then 0 else x/y)::s) L A P := rfl
  simpa only [ite_eq_right hy] using he

private theorem counted_zero (c : Cell) (ρ n : ℕ) (d b : ℝ) :
    counted (arg c ρ n d b) 0 = arg c ρ n d b := by
  funext j; fin_cases j <;> rfl

private theorem save_depth (c : Cell) (ρ n i : ℕ) (d b : ℝ) :
    Function.update (counted (arg c ρ (n+1) d b) i) 10
      (counted (arg c ρ (n+1) d b) i 10 - 1) = counted (arg c ρ n d b) i := by
  have h : ((n+1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  change Function.update (counted (arg c ρ (n+1) d b) i) 10
    (((n+1 : ℕ) : ℝ) - 1) = _
  rw [h]
  funext j; fin_cases j <;> rfl

private theorem save_threshold (c : Cell) (ρ n i : ℕ) (d b : ℝ) :
    Function.update (counted (arg c ρ n d b) i) 11 (d/ρ) =
      counted (arg c ρ n (d/ρ) b) i := by
  funext j; fin_cases j <;> rfl

private theorem clear_count (c : Cell) (ρ n i : ℕ) (d b : ℝ) :
    Function.update (counted (arg c ρ n d b) i) 13 0 = arg c ρ n d b := by
  funext j; fin_cases j <;> rfl

private theorem reduce_eq (h : Wired M l) (ρ n i : ℕ) (hρ : (ρ : ℝ) ≠ 0)
    (c : Cell) (d b : ℝ) (s L P : List ℝ) :
    M.step^[13] (mem (l.call+21) (counted (arg c ρ (n+1) d b) i) s L [] P) =
      mem (if (i : ℝ) ≤ d/ρ then l.call else l.call+34) (arg c ρ n (d/ρ) b) s L [] P := by
  have h11 : counted (arg c ρ n d b) i 11 = d := rfl
  have h14 : counted (arg c ρ n d b) i 14 = (ρ : ℝ) := rfl
  have h13 : counted (arg c ρ n (d/ρ) b) i 13 = (i : ℝ) := Function.update_self ..
  have h11' : arg c ρ n (d/ρ) b 11 = d/ρ := rfl
  refine h.reduce.line rfl ?_
  simp only [reduceCode,Line,load,one,sub,save,save_depth,h11,h14,
    div_act _ _ _ _ _ _ _ _ hρ,save_threshold,h13,zero,clear_count,h11',branch,
    pc,or_true,true_or,true_and,eq_self]

private theorem reduce_trip (h : Wired M l) (ρ n : ℕ) (hρ : 1 < ρ)
    (D : Block) (c : Cell) (d b : ℝ) (r : Answer) (S : List ℝ) :
    Trip M.step Store.width
      (mem (l.call+21) (counted (arg c ρ (n+1) d b) D.data.length)
        (ans r) (flatten rowWords D.data) [] S)
      (entry (if (D.data.length : ℝ) ≤ d/ρ then l.call else l.split) ρ n D c (d/ρ) b r S)
      14 (50+5*D.data.length+S.length) := by
  have hp : (ρ : ℝ) ≠ 0 := by exact_mod_cast (show ρ ≠ 0 by omega)
  have he := reduce_eq h ρ n D.data.length hp c d b (ans r) (flatten rowWords D.data) S
  by_cases hk : (D.data.length : ℝ) ≤ d/ρ
  · rw [ite_eq_left hk] at he ⊢
    apply (M.trip_of_eq he).mono (by omega)
    simp only [mem_width,ans,flatten_length,List.length_cons,List.length_nil]; omega
  · rw [ite_eq_right hk] at he ⊢
    have hs : M.step^[1] (entry (l.call+34) ρ n D c (d/ρ) b r S) =
        entry l.split ρ n D c (d/ρ) b r S := h.split.single _ rfl
    apply ((M.trip_of_eq he).join (M.trip_of_eq hs)).mono (by omega)
    simp only [max_le_iff,mem_width,ans,flatten_length,List.length_cons,List.length_nil]; omega

theorem dispatch_trip (h : M.Fits l.call (dispatch l)) (ρ n : ℕ) (hρ : 1 < ρ)
    (D : Block) (c : Cell) (d b : ℝ) (r : Answer) (S : List ℝ) :
    Trip M.step Store.width (entry l.call ρ (n+1) D c d b r S)
      (entry (if (D.data.length : ℝ) ≤ d/ρ then l.call else l.split) ρ n D c (d/ρ) b r S)
      (30*D.data.length+19) (50+5*D.data.length+S.length) := by
  have hw := wired h
  have hg := guard_eq hw (arg c ρ (n+1) d b) (ans r) (flatten rowWords D.data) [] S
  have hn : ¬ arg c ρ (n+1) d b 10 ≤ 0 := by
    change ¬ ((n+1 : ℕ) : ℝ) ≤ 0
    exact_mod_cast (show ¬ n+1 ≤ 0 by omega)
  rw [ite_eq_right hn] at hg
  have hg' : M.step^[3] (entry l.call ρ (n+1) D c d b r S) =
      mem (l.call+3) (arg c ρ (n+1) d b) (ans r) (flatten rowWords D.data) [] S := hg
  have hc := count_trip hw (arg c ρ (n+1) d b) 0 D.data (ans r) [] S
  simp only [counted_zero,Nat.zero_add,List.append_nil,List.length_nil,Nat.add_zero] at hc
  have hd := Scan.drain_trip [] (flatten rowWords D.data).reverse S hw.restore
    (counted (arg c ρ (n+1) d b) D.data.length) (ans r)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,flatten_length,
    List.length_nil,Nat.add_zero] at hd
  apply ((((M.trip_of_eq hg').join hc).join hd).join (reduce_trip hw ρ n hρ D c d b r S)).mono
  · omega
  · simp only [max_le_iff,entry_width,ans,List.length_cons,List.length_nil]; omega

end
end Lumii.PlaneCut.Ram.Dfs
