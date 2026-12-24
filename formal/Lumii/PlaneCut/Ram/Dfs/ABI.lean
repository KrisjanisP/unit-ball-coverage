import Lumii.PlaneCut.Ram.Tapes
import Lumii.PlaneCut.Control.Runs

/-!
Calling convention for the numerical depth-first traversal. Tape 0
contains the current block. Tape 1 is temporary. Tape 2 holds tagged
siblings and the count and rows needed to restore each suspended parent.
The answer travels on the operand stack. Work and space meters are ghost
variables, never fields required by this layout.
-/

namespace Lumii.PlaneCut.Ram.Dfs
noncomputable section
open Input Direct Device Control Scan

structure Labels where
  call : ℕ
  leaf : ℕ
  split : ℕ
  visit : ℕ
  ret : ℕ

def ans (r : Answer) := [r.1 0,r.1 1,r.2]

def arg (c : Cell) (ρ n : ℕ) (d b : ℝ) : Fin 15 → ℝ :=
  regs c ![(n:ℝ),d,b,0,(ρ:ℝ)]

def entry (p ρ n : ℕ) (D : Block) (c : Cell) (d b : ℝ) (r : Answer) (S : List ℝ) :=
  mem p (arg c ρ n d b) (ans r) (flatten rowWords D.data) [] S

def queue (k ρ n : ℕ) (d b : ℝ) : List Cell → List ℝ → List ℝ
  | [], S => 0 :: S
  | c::U, S => 1 :: (List.ofFn (cellWords c) ++
      (k : ℝ) :: (ρ : ℝ) :: (n : ℝ) :: d :: b :: queue k ρ n d b U S)

def waiting (p : ℕ) (v : Fin 15 → ℝ) (ρ n : ℕ) (D : Block) (d b : ℝ)
    (U : List Cell) (r : Answer) (S : List ℝ) :=
  mem p v (ans r) (flatten rowWords D.data) [] (queue D.data.length ρ n d b U S)

def parent (D : Block) (S : List ℝ) :=
  (D.data.length : ℝ) :: (flatten rowWords D.data ++ S)

def back (p : ℕ) (v : Fin 15 → ℝ) (r : Answer) (S : List ℝ) :=
  mem p v (ans r) [] [] S

theorem queue_length (k ρ n : ℕ) (d b : ℝ) (U : List Cell) (S : List ℝ) :
    (queue k ρ n d b U S).length = 1+16*U.length+S.length := by
  induction U with
  | nil => simp [queue,add_comm]
  | cons c U ih =>
    simp only [queue,List.length_cons,List.length_append,List.length_ofFn,ih]; omega

theorem parent_length (D : Block) (S : List ℝ) :
    (parent D S).length = 1+5*D.data.length+S.length := by
  simp only [parent,List.length_cons,List.length_append,flatten_length]; omega

theorem entry_width (p ρ n : ℕ) (D : Block) (c : Cell) (d b : ℝ) (r : Answer) (S : List ℝ) :
    (entry p ρ n D c d b r S).width = 23+5*D.data.length+S.length := by
  simp only [entry,mem_width,ans,List.length_cons,List.length_nil,flatten_length,add_zero]

theorem back_width (p : ℕ) (v : Fin 15 → ℝ) (r : Answer) (S : List ℝ) :
    (back p v r S).width = 23+S.length := by
  simp only [back,mem_width,ans,List.length_cons,List.length_nil,add_zero]

theorem zero (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) :
    act (.scalar .zero) (mem a v s L A P) = mem (a+1) v (0::s) L A P := rfl

theorem one (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) :
    act (.scalar .one) (mem a v s L A P) = mem (a+1) v (1::s) L A P := rfl

theorem sub (a : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) (x y : ℝ) :
    act (.scalar .sub) (mem a v (y::x::s) L A P) = mem (a+1) v ((x-y)::s) L A P := rfl

theorem branch (a b : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) (x y : ℝ) :
    act (.branch b) (mem a v (y::x::s) L A P) =
      mem (if x ≤ y then b else a+1) v s L A P := rfl

theorem jump (a b : ℕ) (v : Fin 15 → ℝ) (s L A P : List ℝ) :
    act (.jump b) (mem a v s L A P) = mem b v s L A P := rfl

end
end Lumii.PlaneCut.Ram.Dfs
