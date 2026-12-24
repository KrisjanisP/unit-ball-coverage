import Lumii.PlaneCut.Ram.Device.Line
import Lumii.PlaneCut.Ram.Device.Growth
import Lumii.PlaneCut.Weighted.Block

/-!
Relocatable code for a child scan. Registers 0 through 9 hold the cell
and 10 through 14 hold a row. Tape 0 is the input and final output.
Tape 1 stores retained words in reverse order. Tape 2 is reserved for
the caller. The discarded contribution accumulates on the operand stack.
-/

namespace Lumii.PlaneCut.Ram.Scan
noncomputable section
open Input Direct Device Control

abbrev Ins := Op 15 2
abbrev Mem := Store 15 2
abbrev Machine := Device 15 2

def fetch (a : ℕ) : List Ins :=
  [.pop 0 (a+5282),.save 10,.pop 0 (a+5282),.save 11,
   .pop 0 (a+5282),.save 12,.pop 0 (a+5282),.save 13,
   .pop 0 (a+5282),.save 14,.scalar .one]

def test (a : ℕ) : List Ins := [.push 1,.branch (a+5269)]

def omitRow (a : ℕ) : List Ins :=
  [.pop 1 (a+5285),.scalar .add,.jump (a+1)]

def keepRow (a : ℕ) : List Ins :=
  [.pop 1 (a+5285),.scalar (.load 10),.push 1,.scalar (.load 11),.push 1,
   .scalar (.load 12),.push 1,.scalar (.load 13),.push 1,.scalar (.load 14),.push 1,
   .save 10,.jump (a+1)]

def drain (a : ℕ) : List Ins := [.pop 1 (a+5285),.push 0,.jump (a+5282)]

def code (a : ℕ) : List Ins :=
  [.scalar .zero] ++ (fetch a ++ (Bundle.code.map Op.scalar ++
    (test a ++ (omitRow a ++ (keepRow a ++ drain a)))))

theorem code_length (a : ℕ) : (code a).length = 5285 := by
  simp only [code,List.length_append,List.length_map,Bundle.code_length]
  norm_num [fetch,test,omitRow,keepRow,drain]

structure Wired (M : Machine) (a : ℕ) : Prop where
  init : M.Fits a [.scalar .zero]
  read : M.Fits (a+1) (fetch a)
  body : M.Fits (a+12) (Bundle.code.map Op.scalar)
  cond : M.Fits (a+5264) (test a)
  omitRow : M.Fits (a+5266) (Scan.omitRow a)
  keepRow : M.Fits (a+5269) (Scan.keepRow a)
  drain : M.Fits (a+5282) (Scan.drain a)

variable {M : Machine} {a : ℕ}

theorem wired (h : M.Fits a (code a)) : Wired M a := by
  unfold code at h
  have f := h.right
  have g := f.right
  have i := g.right
  rw [List.length_map,Bundle.code_length] at i
  exact ⟨h.left,f.left,g.left,i.left,i.right.left,i.right.right.left,i.right.right.right⟩

def mem (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) : Mem := ⟨a,v,s,![L,A,P]⟩

theorem mem_width (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) :
    (mem a v s L A P).width = 20+s.length+L.length+A.length+P.length := by
  simp [mem,Store.width,Fin.sum_univ_succ]; omega

theorem pop0 (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) (x : ℝ) (b : ℕ) :
    act (.pop 0 b) (mem a v s (x::L) A P) = mem (a+1) v (x::s) L A P := by
  change Store.mk _ _ _ (Function.update ![x::L,A,P] 0 L) = _
  have h : Function.update ![x::L,A,P] 0 L = ![L,A,P] := by
    funext j; fin_cases j <;> rfl
  rw [h]; rfl

theorem pop1 (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) (x : ℝ) (b : ℕ) :
    act (.pop 1 b) (mem a v s L (x::A) P) = mem (a+1) v (x::s) L A P := by
  change Store.mk _ _ _ (Function.update ![L,x::A,P] 1 A) = _
  have h : Function.update ![L,x::A,P] 1 A = ![L,A,P] := by
    funext j; fin_cases j <;> rfl
  rw [h]; rfl

theorem pop2 (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) (x : ℝ) (b : ℕ) :
    act (.pop 2 b) (mem a v s L A (x::P)) = mem (a+1) v (x::s) L A P := by
  change Store.mk _ _ _ (Function.update ![L,A,x::P] 2 P) = _
  have h : Function.update ![L,A,x::P] 2 P = ![L,A,P] := by
    funext j; fin_cases j <;> rfl
  rw [h]; rfl

theorem push0 (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) (x : ℝ) :
    act (.push 0) (mem a v (x::s) L A P) = mem (a+1) v s (x::L) A P := by
  change Store.mk _ _ _ (Function.update ![L,A,P] 0 (x::L)) = _
  have h : Function.update ![L,A,P] 0 (x::L) = ![x::L,A,P] := by
    funext j; fin_cases j <;> rfl
  rw [h]; rfl

theorem push1 (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) (x : ℝ) :
    act (.push 1) (mem a v (x::s) L A P) = mem (a+1) v s L (x::A) P := by
  change Store.mk _ _ _ (Function.update ![L,A,P] 1 (x::A)) = _
  have h : Function.update ![L,A,P] 1 (x::A) = ![L,x::A,P] := by
    funext j; fin_cases j <;> rfl
  rw [h]; rfl

theorem push2 (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) (x : ℝ) :
    act (.push 2) (mem a v (x::s) L A P) = mem (a+1) v s L A (x::P) := by
  change Store.mk _ _ _ (Function.update ![L,A,P] 2 (x::P)) = _
  have h : Function.update ![L,A,P] 2 (x::P) = ![L,A,x::P] := by
    funext j; fin_cases j <;> rfl
  rw [h]; rfl

theorem save (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) (x : ℝ) (i : Fin 15) :
    act (.save i) (mem a v (x::s) L A P) =
      mem (a+1) (Function.update v i x) s L A P := rfl

theorem load (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) (i : Fin 15) :
    act (.scalar (.load i)) (mem a v s L A P) = mem (a+1) v (v i::s) L A P := rfl

theorem add (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) (x y : ℝ) :
    act (.scalar .add) (mem a v (y::x::s) L A P) = mem (a+1) v ((x+y)::s) L A P := rfl

theorem pc (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) :
    (mem a v s L A P).pc = a := rfl

def regs (c : Cell) (v : Fin 5 → ℝ) : Fin 15 → ℝ := Fin.append (cellWords c) v
def words (r : Row) := List.ofFn (rowWords r)

theorem words_length (r : Row) : (words r).length = 5 := List.length_ofFn

variable (c : Cell) (r : Row) (v : Fin 5 → ℝ) (e : ℝ) (L A P : List ℝ)

theorem Wired.fetch_eq (h : Wired M a) :
    M.step^[11] (mem (a+1) (regs c v) [e] (words r ++ L) A P) =
      mem (a+12) (Bundle.input c r) [1,e] L A P := by
  refine h.read.line rfl ?_
  simp only [fetch,words,List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append,
    Line,pop0,save,pc,or_true,true_or,true_and,eq_self]
  change mem _ _ _ _ _ _ = _
  congr 1
  funext j; fin_cases j <;> rfl

theorem Wired.discard_eq (h : Wired M a) (v : Fin 15 → ℝ) (fee : ℝ) :
    M.step^[3] (mem (a+5266) v [e] L (fee::A) P) =
      mem (a+1) v [e+fee] L A P := by
  refine h.omitRow.line rfl ?_
  simp only [Scan.omitRow,Line,pop1,pc,or_true,true_or,true_and,eq_self]
  exact ⟨Or.inr rfl,rfl⟩

theorem Wired.keep_eq (h : Wired M a) (fee : ℝ) :
    M.step^[13] (mem (a+5269) (Bundle.input c r) [e] L (fee::A) P) =
      mem (a+1) (regs c (Function.update (rowWords r) 0 fee)) [e] L
        ((words r).reverse ++ A) P := by
  refine h.keepRow.line rfl ?_
  simp only [Scan.keepRow,Line,pop1,load,push1,save,pc,or_true,true_or,true_and,eq_self]
  change mem _ _ _ _ _ _ = _
  simp only [words,List.ofFn_succ,List.ofFn_zero,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append]
  congr 1
  funext j; fin_cases j <;> rfl

theorem drain_eq {b : ℕ} (h : M.Fits a [.pop 1 b,.push 0,.jump a])
    (v : Fin 15 → ℝ) (s : List ℝ) (x : ℝ) :
    M.step^[3] (mem a v s L (x::A) P) = mem a v s (x::L) A P := by
  refine h.line rfl ?_
  simp only [Line,pop1,push0,pc,or_true,true_or,true_and,eq_self]
  rfl

theorem drain_trip {b : ℕ} (h : M.Fits a [.pop 1 b,.push 0,.jump a])
    (v : Fin 15 → ℝ) (s : List ℝ) :
    Trip M.step Store.width (mem a v s L A P) (mem b v s (A.reverse ++ L) [] P)
      (3*A.length+1) (23+s.length+L.length+A.length+P.length) := by
  induction A generalizing L with
  | nil =>
    have hf : M.Fits a ([.pop 1 b] ++ [.push 0,.jump a]) := h
    have he := hf.left.single (mem a v s L [] P) rfl
    apply (M.trip_of_eq (i := 1) he).mono le_rfl
    simp only [mem_width,List.length_nil]; omega
  | cons x A ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ((M.trip_of_eq (drain_eq L A P h v s x)).join (ih (x::L))).mono
    · omega
    · simp only [mem_width,List.length_cons]; omega

end
end Lumii.PlaneCut.Ram.Scan
