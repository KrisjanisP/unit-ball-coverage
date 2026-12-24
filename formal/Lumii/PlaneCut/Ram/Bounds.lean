import Lumii.PlaneCut.Ram.Group
import Lumii.PlaneCut.Control.Boot

/-!
Use the grouped tape itself to determine the initial square, active
length, and exterior score. Restore it in the same order. No row count
is supplied to this ROM and no second input tape needs to be initialized.
-/

namespace Lumii.PlaneCut.Ram.Bounds
noncomputable section
open Input Device Control Scan

def init : List Ins :=
  [.scalar .zero,.save 5,.scalar .zero,.save 6,.scalar .zero,.save 7]

def readCode (a : ℕ) : List Ins :=
  [.pop 0 (a+61),.save 0,.pop 0 (a+61),.save 1,.pop 0 (a+61),.save 2,
   .pop 0 (a+61),.save 3,.pop 0 (a+61),.save 4]

def stash : List Ins :=
  [.scalar (.load 0),.push 1,.scalar (.load 1),.push 1,.scalar (.load 2),.push 1,
   .scalar (.load 3),.push 1,.scalar (.load 4),.push 1,
   .scalar (.load 5),.scalar .one,.scalar .add,.save 5,
   .scalar (.load 7),.scalar (.load 4),.scalar .add,.save 7]

def index (i : Fin 3) : Fin 15 := i.castLE (by decide)
def extent := Boot.extent.plug (Expr.load ∘ index)
def update : Expr 15 := .le (.load 6) extent extent (.load 6)

theorem update_length : update.code.length = 25 := by rw [Expr.code_length]; decide

def commit (a : ℕ) : List Ins := [.save 6,.jump (a+6)]
def restore (a : ℕ) : List Ins := [.pop 1 (a+64),.push 0,.jump (a+61)]
def finish : List Ins := [.scalar .one,.scalar (.load 6),.scalar .add,.save 6]

def code (a : ℕ) :=
  init ++ (readCode a ++ (stash ++ (update.code.map Op.scalar ++
    (commit a ++ (restore a ++ finish)))))

theorem code_length (a : ℕ) : (code a).length = 68 := by
  simp only [code,List.length_append,List.length_map,update_length]
  rfl

structure Wired (M : Machine) (a : ℕ) : Prop where
  start : M.Fits a init
  read : M.Fits (a+6) (readCode a)
  park : M.Fits (a+16) stash
  body : M.Fits (a+34) (update.code.map Op.scalar)
  saveMax : M.Fits (a+59) (commit a)
  drain : M.Fits (a+61) (restore a)
  done : M.Fits (a+64) finish

variable {M : Machine} {a : ℕ}

theorem wired (h : M.Fits a (code a)) : Wired M a := by
  unfold code at h
  have f := h.right.right.right
  have g := f.right
  rw [List.length_map,update_length] at g
  exact ⟨h.left,h.right.left,h.right.right.left,f.left,g.left,g.right.left,g.right.right⟩

def fields (v : Fin 15 → ℝ) (k : ℕ) (x e : ℝ) : Fin 15 → ℝ :=
  ![v 0,v 1,v 2,v 3,v 4,(k:ℝ),x,e,v 8,v 9,v 10,v 11,v 12,v 13,v 14]

private theorem zero (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) :
    act (.scalar .zero) (mem a v s L A P) = mem (a+1) v (0::s) L A P := rfl

private theorem one (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) :
    act (.scalar .one) (mem a v s L A P) = mem (a+1) v (1::s) L A P := rfl

variable (v : Fin 15 → ℝ) (r : Row) (k : ℕ) (x e : ℝ) (L A : List ℝ)

theorem update_val :
    update.val (fields (Group.incoming r v) k x e) = max x (Boot.radius r) := by
  have he : extent.val (fields (Group.incoming r v) k x e) = Boot.radius r := by
    rw [extent,Expr.val_plug,Boot.radius,Expr.compute_eq]
    congr 1
    funext j; fin_cases j <;> rfl
  rw [update,Expr.val,he,max_def]
  rfl

theorem Wired.start_eq (h : Wired M a) :
    M.step^[6] (mem a v [] L [] []) = mem (a+6) (fields v 0 0 0) [] L [] [] := by
  refine h.start.line rfl ?_
  simp only [init,Line,zero,save,pc,or_true,true_and,eq_self]
  congr 1
  simp only [fields,Nat.cast_zero]
  funext j; fin_cases j <;> rfl

theorem Wired.read_eq (h : Wired M a) :
    M.step^[10] (mem (a+6) (fields v k x e) [] (words r ++ L) A []) =
      mem (a+16) (fields (Group.incoming r v) k x e) [] L A [] := by
  refine h.read.line rfl ?_
  simp only [readCode,words,List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append,
    Line,pop0,save,pc,or_true,true_and,eq_self]
  congr 1
  funext j; fin_cases j <;> rfl

theorem Wired.park_eq (h : Wired M a) :
    M.step^[18] (mem (a+16) (fields (Group.incoming r v) k x e) [] L A []) =
      mem (a+34) (fields (Group.incoming r v) (k+1) x (e+r.outside)) [] L
        ((words r).reverse ++ A) [] := by
  refine h.park.line rfl ?_
  simp only [stash,Line,load,push1,one,Scan.add,save,pc,or_true,true_and,eq_self]
  congr 1
  simp only [fields,Nat.cast_add,Nat.cast_one]
  funext j; fin_cases j <;> rfl

theorem Wired.commit_eq (h : Wired M a) (y : ℝ) :
    M.step^[2] (mem (a+59) (fields v k x e) [y] L A []) =
      mem (a+6) (fields v k y e) [] L A [] := by
  refine h.saveMax.line rfl ?_
  simp only [commit,Line,save,pc,or_true,true_or,true_and,eq_self]
  change mem _ _ _ _ _ _ = _
  congr 1
  funext j; fin_cases j <;> rfl

theorem Wired.row_eq (h : Wired M a) :
    M.step^[55] (mem (a+6) (fields v k x e) [] (words r ++ L) A []) =
      mem (a+6) (fields (Group.incoming r v) (k+1) (max x (Boot.radius r)) (e+r.outside))
        [] L ((words r).reverse ++ A) [] := by
  let u := Group.incoming r v
  let f := fields u (k+1) x (e+r.outside)
  let B := (words r).reverse ++ A
  have g := h.body.scalar (x := mem (a+34) f [] L B []) rfl _ (List.prefix_refl _) _
    (update.run_code f [])
  rw [update_length] at g
  have hb : M.step^[25] (mem (a+34) f [] L B []) =
      mem (a+59) f [max x (Boot.radius r)] L B [] := by
    rw [← update_val v r (k+1) x (e+r.outside)]
    exact g
  rw [show 55 = 2+25+18+10 by decide,Function.iterate_add_apply,h.read_eq,
    Function.iterate_add_apply,h.park_eq,Function.iterate_add_apply,hb,h.commit_eq]

theorem Wired.done_eq (h : Wired M a) :
    M.step^[4] (mem (a+64) (fields v k x e) [] L [] []) =
      mem (a+68) (fields v k (1+x) e) [] L [] [] := by
  refine h.done.line rfl ?_
  simp only [finish,Line,one,load,Scan.add,save,pc,or_true,true_and,eq_self]
  congr 1
  funext j; fin_cases j <;> rfl

end
end Lumii.PlaneCut.Ram.Bounds
