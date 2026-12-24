import Lumii.PlaneCut.Ram.Dfs.ABI

/-!
Return from a block by reading only the suspended parent's count and rows.
Tape 1 reverses those rows word by word before they are restored to tape 0.
An empty tape 2 at entry instead terminates the root call.
-/

namespace Lumii.PlaneCut.Ram.Dfs
noncomputable section
open Input Direct Device Control Scan

private def resumeHeader (exit : ℕ) : List Ins := [.pop 2 exit, .save 14]

private def resumeRows (a exit : ℕ) : List Ins :=
  [.scalar (.load 14), .scalar .zero, .branch (a+20),
   .pop 2 exit, .push 1, .pop 2 exit, .push 1, .pop 2 exit, .push 1,
   .pop 2 exit, .push 1, .pop 2 exit, .push 1,
   .scalar (.load 14), .scalar .one, .scalar .sub, .save 14, .jump (a+2)]

def resume (l : Labels) (exit : ℕ) : List Ins :=
  resumeHeader exit ++ (resumeRows l.ret exit ++ [.pop 1 l.visit, .push 0, .jump (l.ret+20)])

theorem resume_length (l : Labels) (exit : ℕ) : (resume l exit).length = 23 := rfl

private def counter (v : Fin 15 → ℝ) (k : ℕ) :=
  Function.update v 14 (k : ℝ)

private theorem flat_cons (r : Row) (L : List Row) :
    flatten rowWords (r::L) = words r ++ flatten rowWords L := rfl

variable {M : Machine} {l : Labels}

private theorem header_eq (h : M.Fits l.ret (resumeHeader M.rom.length))
    (v : Fin 15 → ℝ) (s P : List ℝ) (k : ℕ) :
    M.step^[2] (mem l.ret v s [] [] ((k : ℝ)::P)) =
      mem (l.ret+2) (counter v k) s [] [] P := by
  refine h.line rfl ?_
  simp only [resumeHeader,Line,pop2,save,pc,or_true,true_and,eq_self,counter]

private theorem rows_done (h : M.Fits (l.ret+2) (resumeRows l.ret M.rom.length))
    (v : Fin 15 → ℝ) (s A P : List ℝ) :
    M.step^[3] (mem (l.ret+2) (counter v 0) s [] A P) =
      mem (l.ret+20) (counter v 0) s [] A P := by
  have f : M.Fits (l.ret+2)
      ([.scalar (.load 14), .scalar .zero, .branch (l.ret+20)] ++
        (resumeRows l.ret M.rom.length).drop 3) := h
  refine f.left.line rfl ?_
  simp only [Line,load,zero,branch,counter,Function.update_self,Nat.cast_zero,le_refl,
    ite_true,pc,or_true,true_or,true_and,eq_self]

private theorem row_eq (h : M.Fits (l.ret+2) (resumeRows l.ret M.rom.length))
    (v : Fin 15 → ℝ) (s A P : List ℝ) (r : Row) (k : ℕ) :
    M.step^[18] (mem (l.ret+2) (counter v (k+1)) s [] A (words r ++ P)) =
      mem (l.ret+2) (counter v k) s [] ((words r).reverse ++ A) P := by
  refine h.line rfl ?_
  have hp : ¬ ((k : ℝ)+1 ≤ 0) := not_le.mpr (by positivity)
  simp only [resumeRows,Line,load,zero,branch,counter,Function.update_self,hp,ite_false,
    words,List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append,
    pop2,push1,one,sub,save,jump,pc,or_true,true_or,true_and,eq_self,
    List.reverse_cons,List.reverse_nil,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
    Function.update_idem]

private theorem rows_trip (h : M.Fits (l.ret+2) (resumeRows l.ret M.rom.length))
    (v : Fin 15 → ℝ) (s : List ℝ) (L : List Row) (A P : List ℝ) :
    Trip M.step Store.width
      (mem (l.ret+2) (counter v L.length) s [] A (flatten rowWords L ++ P))
      (mem (l.ret+20) (counter v 0) s [] ((flatten rowWords L).reverse ++ A) P)
      (18*L.length+3) (40+s.length+5*L.length+A.length+P.length) := by
  induction L generalizing A with
  | nil =>
    have ht := M.trip_of_eq (rows_done h v s A P)
    change Trip _ _ _ _ 3 (40+s.length+5*0+A.length+P.length)
    apply ht.mono le_rfl
    simp only [mem_width,List.length_nil]
    omega
  | cons r L ih =>
    simp only [flat_cons,List.length_cons,List.append_assoc,List.reverse_append]
    have ht := M.trip_of_eq (row_eq h v s A (flatten rowWords L ++ P) r L.length)
    apply (ht.join (ih ((words r).reverse ++ A))).mono
    · omega
    · simp only [max_le_iff,mem_width,List.length_nil,List.length_append,List.length_reverse,
        words_length,flatten_length]
      omega

theorem return_trip {M : Machine} {l : Labels}
    (h : M.Fits l.ret (resume l M.rom.length)) (v : Fin 15 → ℝ) (D : Block)
    (r : Answer) (S : List ℝ) :
    ∃ w, Trip M.step Store.width (back l.ret v r (parent D S))
      (mem l.visit w (ans r) (flatten rowWords D.data) [] S)
      (33*D.data.length+6) (50+5*D.data.length+S.length) := by
  unfold resume at h
  have hstart := M.trip_of_eq (header_eq h.left v (ans r) (flatten rowWords D.data ++ S)
    D.data.length)
  have hrows := rows_trip h.right.left v (ans r) D.data [] S
  simp only [List.append_nil,List.length_nil,add_zero] at hrows
  have hrestore := drain_trip [] (flatten rowWords D.data).reverse S
    (a := l.ret+20) (b := l.visit) h.right.right (counter v 0) (ans r)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,flatten_length,
    List.length_nil,add_zero] at hrestore
  refine ⟨counter v 0, ((hstart.join hrows).join hrestore).mono ?_ ?_⟩
  · omega
  · simp only [max_le_iff,mem_width,ans,List.length_cons,List.length_nil,
      List.length_append,flatten_length]
    omega

theorem exit_eq {M : Machine} {l : Labels}
    (h : M.Fits l.ret (resume l M.rom.length)) (v : Fin 15 → ℝ) (r : Answer) :
    M.step (back l.ret v r []) = back M.rom.length v r [] := by
  unfold resume at h
  have f : M.Fits l.ret ([.pop 2 M.rom.length] ++ [.save 14]) := h.left
  exact f.left.single (back l.ret v r []) rfl

end
end Lumii.PlaneCut.Ram.Dfs
