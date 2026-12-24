import Lumii.PlaneCut.Ram.Scan

/-! Square the third word of each row before passing it to the solver. -/

namespace Lumii.PlaneCut.Ram.Radius
noncomputable section
open Input Scan Device Control

def square (r : Row) : Row := ⟨(r.key.1,r.key.2^2),r.inside,r.outside⟩

private def transfer : List Ins :=
  [.pop 0 15,.push 1,.pop 0 15,.push 1,.pop 0 15,.save 0,
   .scalar (.load 0),.scalar (.load 0),.scalar .mul,.push 1,
   .pop 0 15,.push 1,.pop 0 15,.push 1,.jump 0]

private def restore : List Ins := [.pop 1 18,.push 0,.jump 15]
private def clear : List Ins := [.scalar .zero,.save 0]

def code : List Ins := transfer ++ (restore ++ clear)

theorem code_length : code.length = 20 := rfl

private def scratch (x : ℝ) : Fin 15 → ℝ := Function.update (fun _ => 0) 0 x

private theorem scratch_zero : scratch 0 = fun _ => 0 :=
  Function.update_eq_self _ _

private theorem mul (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) (x y : ℝ) :
    act (.scalar .mul) (mem a v (y::x::s) L A P) =
      mem (a+1) v ((x*y)::s) L A P := rfl

private theorem zero (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) :
    act (.scalar .zero) (mem a v s L A P) = mem (a+1) v (0::s) L A P := rfl

variable {M : Machine}

private theorem transfer_row (h : M.Fits 0 transfer) (x : ℝ) (r : Row)
    (L A : List ℝ) :
    M.step^[15] (mem 0 (scratch x) [] (words r ++ L) A []) =
      mem 0 (scratch r.key.2) [] L ((words (square r)).reverse ++ A) [] := by
  refine h.line rfl ?_
  simp only [transfer,words,List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append,
    Line,pop0,push1,save,load,mul,pc,or_true,true_or,true_and,eq_self,scratch,
    Function.update_idem,Function.update_self,List.reverse_cons,List.reverse_nil,
    rowWords,square,pow_two]
  rfl

private theorem transfer_trip (h : M.Fits 0 transfer) (x : ℝ) (L : List Row)
    (A : List ℝ) :
    ∃ y, Trip M.step Store.width (mem 0 (scratch x) [] (flatten rowWords L) A [])
      (mem 15 (scratch y) [] [] ((flatten rowWords (L.map square)).reverse ++ A) [])
      (15*L.length+1) (35+5*L.length+A.length) := by
  induction L generalizing x A with
  | nil =>
    have hf : M.Fits 0 ([.pop 0 15] ++ transfer.tail) := h
    have he := hf.left.single (mem 0 (scratch x) [] [] A []) rfl
    refine ⟨x,(M.trip_of_eq (i := 1) he).mono le_rfl ?_⟩
    simp only [mem_width,List.length_nil]; omega
  | cons r L ih =>
    have he (r : Row) (L : List Row) : flatten rowWords (r::L) =
        words r ++ flatten rowWords L := rfl
    rw [List.map_cons,he,he,List.reverse_append,List.append_assoc]
    obtain ⟨y,hy⟩ := ih r.key.2 ((words (square r)).reverse ++ A)
    refine ⟨y,((M.trip_of_eq (transfer_row h x r (flatten rowWords L) A)).join hy).mono ?_ ?_⟩
    · simp only [List.length_cons]; omega
    · simp only [max_le_iff,mem_width,flatten_length,List.length_cons,List.length_append,
        List.length_reverse,words_length,List.length_nil]
      omega

private theorem clear_eq (h : M.Fits 18 clear) (x : ℝ) (L : List ℝ) :
    M.step^[2] (mem 18 (scratch x) [] L [] []) = mem 20 (fun _ => 0) [] L [] [] := by
  refine h.line rfl ?_
  simp only [clear,Line,zero,save,pc,or_true,true_and,eq_self,scratch,
    Function.update_idem,Function.update_eq_self]

private theorem start_eq (a : ℕ) (L : List Row) :
    ({Store.start L with pc := a} : Mem) =
      mem a (fun _ => 0) [] (flatten rowWords L) [] [] := by
  dsimp only [Store.start,mem]
  congr 1
  funext j; fin_cases j <;> rfl

theorem pass (h : M.Fits 0 code) (L : List Row) :
    Trip M.step Store.width (Store.start L) ({Store.start (L.map square) with pc := code.length} : Mem)
      (30*L.length+4) (40+5*L.length) := by
  unfold code at h
  have hr : M.Fits 15 (restore ++ clear) := h.right
  have hc : M.Fits 18 clear := hr.right
  obtain ⟨y,ht⟩ := transfer_trip h.left 0 L []
  simp only [scratch_zero,List.append_nil] at ht
  have hd := Scan.drain_trip (a := 15) (b := 18) [] ((flatten rowWords (L.map square)).reverse)
    [] hr.left (scratch y) []
  simp only [List.reverse_reverse,List.append_nil] at hd
  change Trip M.step Store.width ({Store.start L with pc := 0} : Mem) _ _ _
  rw [code_length,start_eq,start_eq]
  refine ((ht.join hd).join (M.trip_of_eq (clear_eq hc y _))).mono ?_ ?_
  · simp only [List.length_reverse,flatten_length,List.length_map]; omega
  · simp only [max_le_iff,mem_width,List.length_reverse,flatten_length,List.length_map,List.length_nil]
    omega

end
end Lumii.PlaneCut.Ram.Radius
