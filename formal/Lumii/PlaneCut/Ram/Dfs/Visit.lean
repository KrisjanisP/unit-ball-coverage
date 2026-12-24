import Lumii.PlaneCut.Ram.Dfs.ABI
import Lumii.PlaneCut.Ram.Device.Above

/-!
Visiting siblings. A nonempty tag is followed by ten cell fields and
five numeric parameters. Save the parameters above the incumbent before
executing the copy-and-scan code. When the end tag is reached, release
the current tape one word at a time.
-/

namespace Lumii.PlaneCut.Ram.Dfs
noncomputable section
open Input Direct Device Control Scan

def tagCode (l : Labels) : List Ins :=
  [.pop 2 l.ret,.scalar .zero,.branch (l.visit+5332)]

def fieldsCode (l : Labels) : List Ins :=
  [.pop 2 l.ret,.save 0,.pop 2 l.ret,.save 1,.pop 2 l.ret,.save 2,
   .pop 2 l.ret,.save 3,.pop 2 l.ret,.save 4,.pop 2 l.ret,.save 5,
   .pop 2 l.ret,.save 6,.pop 2 l.ret,.save 7,.pop 2 l.ret,.save 8,
   .pop 2 l.ret,.save 9]

def paramsCode (l : Labels) : List Ins :=
  [.pop 2 l.ret,.pop 2 l.ret,.pop 2 l.ret,.pop 2 l.ret,.pop 2 l.ret]

def launchCode (l : Labels) : List Ins :=
  [.scalar .add,.save 12,.save 11,.save 10,.save 14,.push 2,
   .scalar .zero,.save 13,.jump l.call]

def clearCode (l : Labels) : List Ins := [.pop 0 l.ret,.save 14,.jump (l.visit+5332)]

def visitCode (l : Labels) : List Ins :=
  tagCode l ++ (fieldsCode l ++ (paramsCode l ++
    (childCode (l.visit+28) ++ (launchCode l ++ clearCode l))))

theorem visit_length (l : Labels) : (visitCode l).length = 5335 := by
  simp only [visitCode,List.length_append,child_length]
  norm_num [tagCode,fieldsCode,paramsCode,launchCode,clearCode]

structure Visit (M : Machine) (l : Labels) : Prop where
  tag : M.Fits l.visit (tagCode l)
  fields : M.Fits (l.visit+3) (fieldsCode l)
  params : M.Fits (l.visit+23) (paramsCode l)
  child : M.Fits (l.visit+28) (childCode (l.visit+28))
  launch : M.Fits (l.visit+5323) (launchCode l)
  clear : M.Fits (l.visit+5332) (clearCode l)

variable {M : Machine} {l : Labels}

theorem visit_wired (h : M.Fits l.visit (visitCode l)) : Visit M l := by
  unfold visitCode at h
  have f := h.right.right.right
  have g := f.right
  rw [child_length] at g
  exact ⟨h.left,h.right.left,h.right.right.left,f.left,g.left,g.right⟩

namespace Visit

variable (v : Fin 15 → ℝ) (D : Block) (r : Answer) (L S : List ℝ)

private theorem tag_eq (h : Visit M l) (t : ℝ) :
    M.step^[3] (mem l.visit v (ans r) L [] (t::S)) =
      mem (if t ≤ 0 then l.visit+5332 else l.visit+3) v (ans r) L [] S := by
  refine h.tag.line rfl ?_
  simp only [tagCode,Line,pop2,zero,branch,pc,or_true,true_or,true_and,eq_self]

private theorem clear_trip (h : Visit M l) :
    ∃ w, Trip M.step Store.width (mem (l.visit+5332) v (ans r) L [] S)
      (back l.ret w r S) (3*L.length+1) (26+L.length+S.length) := by
  induction L generalizing v with
  | nil =>
    have hf : M.Fits (l.visit+5332) ([.pop 0 l.ret] ++ (clearCode l).tail) := h.clear
    have he := hf.left.single (mem (l.visit+5332) v (ans r) [] [] S) rfl
    refine ⟨v,(M.trip_of_eq (i := 1) he).mono le_rfl ?_⟩
    simp only [mem_width,ans,List.length_nil,List.length_cons]; omega
  | cons x L ih =>
    have he : M.step^[3] (mem (l.visit+5332) v (ans r) (x::L) [] S) =
        mem (l.visit+5332) (Function.update v 14 x) (ans r) L [] S := by
      refine h.clear.line rfl ?_
      simp only [clearCode,Line,pop0,save,jump,pc,or_true,true_or,true_and,eq_self]
    obtain ⟨w,ht⟩ := ih (Function.update v 14 x)
    refine ⟨w,((M.trip_of_eq he).join ht).mono ?_ ?_⟩
    · rw [List.length_cons]; omega
    · simp only [mem_width,ans,List.length_nil,List.length_cons]; omega

theorem finish_trip (h : Visit M l) (ρ n : ℕ) (d b : ℝ) :
    ∃ w, Trip M.step Store.width (waiting l.visit v ρ n D d b [] r S)
      (back l.ret w r S) (15*D.data.length+4) (27+5*D.data.length+S.length) := by
  have ht := h.tag_eq v r (flatten rowWords D.data) S 0
  rw [ite_eq_left le_rfl] at ht
  obtain ⟨w,hc⟩ := h.clear_trip v r (flatten rowWords D.data) S
  refine ⟨w,((M.trip_of_eq ht).join hc).mono ?_ ?_⟩
  · rw [flatten_length]; omega
  · simp only [mem_width,flatten_length,ans,List.length_nil,List.length_cons]; omega

def tailRegs (v : Fin 15 → ℝ) : Fin 5 → ℝ := ![v 10,v 11,v 12,v 13,v 14]

private theorem fields_eq (h : Visit M l) (c : Cell) :
    M.step^[20] (mem (l.visit+3) v (ans r) L [] (List.ofFn (cellWords c) ++ S)) =
      mem (l.visit+23) (regs c (tailRegs v)) (ans r) L [] S := by
  refine h.fields.line rfl ?_
  simp only [fieldsCode,List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append,
    Line,pop2,save,pc,or_true,true_and,eq_self]
  congr 1
  funext j; fin_cases j <;> rfl

def kept (k ρ n : ℕ) (d b : ℝ) (r : Answer) :=
  b :: d :: (n:ℝ) :: (ρ:ℝ) :: (k:ℝ) :: ans r

private theorem params_eq (h : Visit M l) (k ρ n : ℕ) (d b : ℝ) :
    M.step^[5] (mem (l.visit+23) v (ans r) L []
      ((k:ℝ) :: (ρ:ℝ) :: (n:ℝ) :: d :: b :: S)) =
      mem (l.visit+28) v (kept k ρ n d b r) L [] S := by
  refine h.params.line rfl ?_
  simp only [paramsCode,Line,pop2,pc,or_true,true_and,eq_self]
  rfl

theorem load_eq (h : Visit M l) (c : Cell) (U : List Cell) (ρ n : ℕ) (d b : ℝ) :
    M.step^[28] (waiting l.visit v ρ n D d b (c::U) r S) =
      mem (l.visit+28) (regs c (tailRegs v)) (kept D.data.length ρ n d b r)
        (flatten rowWords D.data) [] (queue D.data.length ρ n d b U S) := by
  rw [waiting,queue,show 28 = 5+20+3 by decide,Function.iterate_add_apply,h.tag_eq,
    ite_eq_right (not_le.mpr zero_lt_one),Function.iterate_add_apply,h.fields_eq,h.params_eq]

theorem launch_eq (h : Visit M l) (c : Cell) (w : Fin 5 → ℝ) (k ρ n : ℕ) (d b e : ℝ) :
    M.step^[9] (mem (l.visit+5323) (regs c w) (e :: kept k ρ n d b r) L [] S) =
      mem l.call (arg c ρ n d (b+e)) (ans r) L [] ((k:ℝ)::S) := by
  refine h.launch.line rfl ?_
  simp only [launchCode,kept,Line,Scan.add,save,push2,zero,jump,pc,or_true,true_or,true_and,eq_self]
  congr 1
  funext j; fin_cases j <;> rfl

/-- Save the suspended block and enter the child in its own registers.
The eight parked operand words include the three-word incumbent. -/
theorem next_trip (h : Visit M l) (c : Cell) (U : List Cell) (ρ n : ℕ) (d b : ℝ) :
    let q := D.scan c.expand
    let T := queue D.data.length ρ n d b U S
    Trip M.step Store.width (waiting l.visit v ρ n D d b (c::U) r S)
      (entry l.call ρ n q.1 c d (b+q.2) r (parent D T))
      (5343*D.data.length+42) (84+10*D.data.length+T.length) := by
  let q := D.scan c.expand
  let T := queue D.data.length ρ n d b U S
  let A := kept D.data.length ρ n d b r
  have hg := M.trip_of_eq (h.load_eq v D r S c U ρ n d b)
  obtain ⟨w,hs⟩ := Scan.child_trip h.child c (tailRegs v) D T
  have ht := M.trip_above hs A
  have he := M.trip_of_eq (h.launch_eq r (flatten rowWords q.1.data)
    (flatten rowWords D.data ++ T) c w D.data.length ρ n d b q.2)
  have hc : q.1.data.length ≤ D.data.length := (Block.retained c.expand D).length_le
  apply ((hg.join ht).join he).mono
  · omega
  · simp only [waiting,mem_width,queue_length,flatten_length,kept,ans,List.length_append,
      List.length_nil,List.length_cons,T,A]
    omega

end Visit
end
end Lumii.PlaneCut.Ram.Dfs
