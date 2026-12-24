import Mathlib

/-!
A postfix stack machine for exact scalar expressions over a fixed input
array. The only literals are zero and one. Both branches of `le` are
evaluated, with guards on division and square root even in unused branches.
-/

namespace Lumii.PlaneCut.Ram

noncomputable section

inductive Expr (n : ℕ) where
  | load (i : Fin n)
  | zero
  | one
  | add (x y : Expr n)
  | sub (x y : Expr n)
  | mul (x y : Expr n)
  | div (x y : Expr n)
  | root (x : Expr n)
  | le (x y a b : Expr n)

inductive Inst (n : ℕ) where
  | load (i : Fin n)
  | zero
  | one
  | add
  | sub
  | mul
  | div
  | root
  | le

variable {n : ℕ}

def Expr.val : Expr n → (Fin n → ℝ) → ℝ
  | .load i, v => v i
  | .zero, _ => 0
  | .one, _ => 1
  | .add x y, v => x.val v + y.val v
  | .sub x y, v => x.val v - y.val v
  | .mul x y, v => x.val v * y.val v
  | .div x y, v => x.val v / y.val v
  | .root x, v => Real.sqrt (x.val v)
  | .le x y a b, v => if x.val v ≤ y.val v then a.val v else b.val v

def Expr.code : Expr n → List (Inst n)
  | .load i => [.load i]
  | .zero => [.zero]
  | .one => [.one]
  | .add x y => x.code ++ y.code ++ [.add]
  | .sub x y => x.code ++ y.code ++ [.sub]
  | .mul x y => x.code ++ y.code ++ [.mul]
  | .div x y => x.code ++ y.code ++ [.div]
  | .root x => x.code ++ [.root]
  | .le x y a b => x.code ++ y.code ++ a.code ++ b.code ++ [.le]

private def step (v : Fin n → ℝ) : Inst n → List ℝ → Option (List ℝ)
  | .load i, s => some (v i :: s)
  | .zero, s => some (0 :: s)
  | .one, s => some (1 :: s)
  | .add, y :: x :: s => some ((x + y) :: s)
  | .sub, y :: x :: s => some ((x - y) :: s)
  | .mul, y :: x :: s => some ((x * y) :: s)
  | .div, y :: x :: s => some ((if y = 0 then 0 else x / y) :: s)
  | .root, x :: s => some ((if x < 0 then 0 else Real.sqrt x) :: s)
  | .le, b :: a :: y :: x :: s => some ((if x ≤ y then a else b) :: s)
  | _, _ => none

def run (v : Fin n → ℝ) (code : List (Inst n)) (stack : List ℝ) : Option (List ℝ) :=
  match code with
  | [] => some stack
  | i :: is => (step v i stack).bind (run v is)

theorem run_append (v : Fin n → ℝ) (p q : List (Inst n)) (stack : List ℝ) :
    run v (p ++ q) stack = (run v p stack).bind (run v q) := by
  induction p generalizing stack with
  | nil => rfl
  | cons i p ih =>
      cases h : step v i stack <;> simp [run, h, ih]

private theorem guarded_div_eq (x y : ℝ) :
    (if y = 0 then 0 else x / y) = x / y := by
  by_cases h : y = 0 <;> simp [h]

private theorem guarded_root_eq (x : ℝ) :
    (if x < 0 then 0 else Real.sqrt x) = Real.sqrt x := by
  split
  · exact (Real.sqrt_eq_zero_of_nonpos (le_of_lt ‹x < 0›)).symm
  · rfl

theorem Expr.run_code (e : Expr n) (v : Fin n → ℝ) (stack : List ℝ) :
    run v e.code stack = some (e.val v :: stack) := by
  induction e generalizing stack <;>
    simp [Expr.code, Expr.val, run_append, run, step, *, guarded_div_eq, guarded_root_eq]

private theorem step_length (v : Fin n → ℝ) (i : Inst n) (s t : List ℝ)
    (h : step v i s = some t) : t.length ≤ s.length + 1 := by
  fun_cases step v i s <;> simp [step] at h <;> subst t <;>
    simp only [List.length_cons] <;> omega

private theorem run_length (v : Fin n → ℝ) (p : List (Inst n)) (s t : List ℝ)
    (h : run v p s = some t) : t.length ≤ s.length + p.length := by
  induction p generalizing s with
  | nil =>
      simp [run] at h
      simp [h]
  | cons i p ih =>
      cases hs : step v i s with
      | none => simp [run, hs] at h
      | some mid =>
          simp [run, hs] at h
          have h₁ := step_length v i s mid hs
          have h₂ := ih mid h
          simp only [List.length_cons]
          omega

theorem Expr.prefix_bound (e : Expr n) (v : Fin n → ℝ) (stack : List ℝ)
    (p : List (Inst n)) (hp : p <+: e.code) :
    ∃ t, run v p stack = some t ∧ t.length ≤ stack.length + e.code.length := by
  obtain ⟨q, hq⟩ := hp
  have h := e.run_code v stack
  rw [← hq, run_append] at h
  cases hs : run v p stack with
  | none => simp [hs] at h
  | some t =>
      have hlen := run_length v p stack t hs
      exact ⟨t, rfl, by rw [← hq, List.length_append]; omega⟩

def Expr.compute (e : Expr n) (v : Fin n → ℝ) : ℝ :=
  match run v e.code [] with
  | some (x :: _) => x
  | _ => 0

theorem Expr.compute_eq (e : Expr n) (v : Fin n → ℝ) : e.compute v = e.val v := by
  simp [Expr.compute, e.run_code]

end
end Lumii.PlaneCut.Ram
