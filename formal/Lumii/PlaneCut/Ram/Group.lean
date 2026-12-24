import Lumii.PlaneCut.Ram.Scan

/-!
Group exact keys on three tapes. First reverse all the input words
onto tape 1. The next row is then read backwards into registers 0-4.
Compare it with rows from tape 0 in registers 5-9, parking the unequal
prefix on tape 2. On equality add both weights; on exhaustion append.
In both cases restore the prefix before seeking the next row.
-/

namespace Lumii.PlaneCut.Ram.Group
noncomputable section
open Input Device Control Scan

def reverseCode (a : ℕ) : List Ins := [.pop 0 (a+3),.push 1,.jump a]

def readCode (a : ℕ) : List Ins :=
  [.pop 1 (a+87),.save 4,.pop 1 (a+87),.save 3,.pop 1 (a+87),.save 2,
   .pop 1 (a+87),.save 1,.pop 1 (a+87),.save 0]

def headCode (a : ℕ) : List Ins :=
  [.pop 0 (a+74),.save 5,.pop 0 (a+74),.save 6,.pop 0 (a+74),.save 7,
   .pop 0 (a+74),.save 8,.pop 0 (a+74),.save 9]

/-- Sum of three squares; comparisons only on the exact key coordinates. -/
def diff : Expr 15 :=
  .add (.dist (.load 0) (.load 1) (.load 5) (.load 6))
    (.sq (.sub (.load 2) (.load 7)))

theorem diff_size : diff.code.length = 23 := by rw [Expr.code_length]; decide

def checkCode (a : ℕ) : List Ins := [.scalar .zero,.branch (a+59)]

def skipCode (a : ℕ) : List Ins :=
  [.scalar (.load 5),.push 2,.scalar (.load 6),.push 2,.scalar (.load 7),.push 2,
   .scalar (.load 8),.push 2,.scalar (.load 9),.push 2,.jump (a+13)]

def mergeCode (a : ℕ) : List Ins :=
  [.scalar (.load 4),.scalar (.load 9),.scalar .add,.push 0,
   .scalar (.load 3),.scalar (.load 8),.scalar .add,.push 0,
   .scalar (.load 7),.push 0,.scalar (.load 6),.push 0,.scalar (.load 5),.push 0,
   .jump (a+84)]

def newCode : List Ins :=
  [.scalar (.load 4),.push 0,.scalar (.load 3),.push 0,.scalar (.load 2),.push 0,
   .scalar (.load 1),.push 0,.scalar (.load 0),.push 0]

def rewindCode (a : ℕ) : List Ins := [.pop 2 (a+3),.push 0,.jump (a+84)]

def code (a : ℕ) : List Ins :=
  reverseCode a ++ (readCode a ++ (headCode a ++ (diff.code.map Op.scalar ++
    (checkCode a ++ (skipCode a ++ (mergeCode a ++ (newCode ++ rewindCode a)))))))

theorem code_length (a : ℕ) : (code a).length = 87 := by
  simp only [code,List.length_append,List.length_map,diff_size]
  rfl

structure Wired (M : Machine) (a : ℕ) : Prop where
  rev : M.Fits a (reverseCode a)
  read : M.Fits (a+3) (readCode a)
  head : M.Fits (a+13) (headCode a)
  norm : M.Fits (a+23) (diff.code.map Op.scalar)
  check : M.Fits (a+46) (checkCode a)
  skip : M.Fits (a+48) (skipCode a)
  merge : M.Fits (a+59) (mergeCode a)
  fresh : M.Fits (a+74) newCode
  rewind : M.Fits (a+84) (rewindCode a)

variable {M : Machine} {a : ℕ}

theorem wired (h : M.Fits a (code a)) : Wired M a := by
  unfold code at h
  have f := h.right.right.right
  have g := f.right
  rw [List.length_map,diff_size] at g
  exact ⟨h.left,h.right.left,h.right.right.left,f.left,g.left,g.right.left,
    g.right.right.left,g.right.right.right.left,g.right.right.right.right⟩

def incoming (r : Row) (v : Fin 15 → ℝ) : Fin 15 → ℝ :=
  ![r.key.1 0,r.key.1 1,r.key.2,r.inside,r.outside,
    v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14]

def pair (r s : Row) (v : Fin 15 → ℝ) : Fin 15 → ℝ :=
  ![r.key.1 0,r.key.1 1,r.key.2,r.inside,r.outside,
    s.key.1 0,s.key.1 1,s.key.2,s.inside,s.outside,v 10,v 11,v 12,v 13,v 14]

variable (r s : Row) (v : Fin 15 → ℝ) (L T A : List ℝ)

theorem diff_iff : diff.val (pair r s v) ≤ 0 ↔ r.key = s.key := by
  simp only [diff,Expr.val,Expr.val_dist,Expr.sq,← sq]
  change (r.key.1 0 - s.key.1 0)^2 + (r.key.1 1 - s.key.1 1)^2 +
    (r.key.2 - s.key.2)^2 ≤ 0 ↔ _
  rw [Prod.ext_iff,Direct.plane_eq_iff]
  constructor
  · intro h
    have hh (x : ℝ) (hx : x^2 ≤ 0) : x = 0 := by nlinarith
    refine ⟨⟨sub_eq_zero.mp (hh _ ?_),sub_eq_zero.mp (hh _ ?_)⟩,sub_eq_zero.mp (hh _ ?_)⟩ <;>
      nlinarith [sq_nonneg (r.key.1 0-s.key.1 0),sq_nonneg (r.key.1 1-s.key.1 1),
        sq_nonneg (r.key.2-s.key.2)]
  · rintro ⟨⟨hx,hy⟩,hr⟩; simp [hx,hy,hr]

theorem Wired.read_eq (h : Wired M a) :
    M.step^[10] (mem (a+3) v [] L ((words r).reverse ++ T) []) =
      mem (a+13) (incoming r v) [] L T [] := by
  refine h.read.line rfl ?_
  simp only [readCode,words,List.ofFn_succ,List.ofFn_zero,List.reverse_cons,List.reverse_nil,
    List.cons_append,List.nil_append,Line,pop1,save,pc,or_true,true_and,eq_self]
  congr 1
  funext j; fin_cases j <;> rfl

theorem Wired.head_eq (h : Wired M a) :
    M.step^[10] (mem (a+13) (incoming r v) [] (words s ++ L) T A) =
      mem (a+23) (pair r s v) [] L T A := by
  refine h.head.line rfl ?_
  simp only [headCode,words,List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append,
    Line,pop0,save,pc,or_true,true_and,eq_self]
  congr 1
  funext j; fin_cases j <;> rfl

theorem Wired.compare_eq (h : Wired M a) :
    M.step^[35] (mem (a+13) (incoming r v) [] (words s ++ L) T A) =
      mem (if r.key = s.key then a+59 else a+48) (pair r s v) [] L T A := by
  have g := h.norm.scalar (x := mem (a+23) (pair r s v) [] L T A) rfl _
    (List.prefix_refl _) _ (diff.run_code _ [])
  rw [diff_size] at g
  have hh : M.step^[2] (mem (a+46) (pair r s v) [diff.val (pair r s v)] L T A) =
      mem (if diff.val (pair r s v) ≤ 0 then a+59 else a+48) (pair r s v) [] L T A :=
    h.check.line rfl ⟨Or.inr rfl,Or.inl rfl,rfl⟩
  simp only [diff_iff] at hh
  rw [show 35 = 2+23+10 by decide,Function.iterate_add_apply,h.head_eq,
    Function.iterate_add_apply,g]
  exact hh

theorem Wired.skip_eq (h : Wired M a) :
    M.step^[11] (mem (a+48) (pair r s v) [] L T A) =
      mem (a+13) (incoming r (pair r s v)) [] L T ((words s).reverse ++ A) := by
  refine h.skip.line rfl ?_
  simp only [skipCode,Line,load,push2,pc,or_true,true_or,true_and,eq_self]
  rfl

theorem Wired.merge_eq (h : Wired M a) :
    M.step^[15] (mem (a+59) (pair r s v) [] L T A) =
      mem (a+84) (pair r s v) [] (words (s.accumulate r) ++ L) T A := by
  refine h.merge.line rfl ?_
  simp only [mergeCode,Line,load,Scan.add,push0,pc,or_true,true_or,true_and,eq_self]
  rfl

theorem Wired.fresh_eq (h : Wired M a) :
    M.step^[10] (mem (a+74) (incoming r v) [] [] T A) =
      mem (a+84) (incoming r v) [] (words r) T A := by
  refine h.fresh.line rfl ?_
  simp only [newCode,Line,load,push0,pc,or_true,true_and,eq_self]
  rfl

end
end Lumii.PlaneCut.Ram.Group
