import Lumii.Driver.ArrayRun

open Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver.Addressed.Primitive
noncomputable section

/-- This unbounded file is only for reasoning about individual blocks with
proved bounded accesses. It is not a finite machine realization. -/
structure File where
  reg : Reg
  top : Lane → ℕ
  tmp : Fin 4 → ℝ
  addr : ℕ
  mem : ℕ → ℝ

def File.Fits (x : File) (b : ℕ) := ∀ a, x.top a ≤ b

def input (x : State) (tmp : Fin 4 → ℝ) (addr : ℕ) : File :=
  ⟨x.reg,x.bank.top,tmp,addr,x.bank.mem⟩

inductive Atom where
  | zero
  | one
  | load (i : Fin 15)
  | save (i : Fin 15)
  | add
  | sub
  | mul
  | div
  | root
  | dec (a : Lane)
  | inc (a : Lane)
  | base (a : Lane)
  | offset (a : Lane)
  | read (i : Fin 4)
  | write (i : Fin 4)

def Atom.act (op : Atom) (x : File) : File :=
  match op with
  | .zero => {x with tmp := Function.update x.tmp 0 0}
  | .one => {x with tmp := Function.update x.tmp 0 1}
  | .load i => {x with tmp := Function.update x.tmp 0 (x.reg i)}
  | .save i => {x with reg := Function.update x.reg i (x.tmp 0)}
  | .add => {x with tmp := Function.update x.tmp 0 (x.tmp 1 + x.tmp 0)}
  | .sub => {x with tmp := Function.update x.tmp 0 (x.tmp 1 - x.tmp 0)}
  | .mul => {x with tmp := Function.update x.tmp 0 (x.tmp 1 * x.tmp 0)}
  | .div => {x with tmp := Function.update x.tmp 0 (x.tmp 1 / x.tmp 0)}
  | .root => {x with tmp := Function.update x.tmp 0 (Real.sqrt (x.tmp 0))}
  | .dec a => {x with top := Function.update x.top a (x.top a - 1)}
  | .inc a => {x with top := Function.update x.top a (x.top a + 1)}
  | .base a => {x with addr := 4 * x.top a}
  | .offset a => {x with addr := x.addr + number a}
  | .read i => {x with tmp := Function.update x.tmp i (x.mem x.addr)}
  | .write i => {x with mem := Function.update x.mem x.addr (x.tmp i)}

def Atom.Safe (op : Atom) (b : ℕ) (x : File) : Prop :=
  match op with
  | .read _ | .write _ => x.addr < 4 * b
  | .dec a => 0 < x.top a
  | .div => x.tmp 0 ≠ 0
  | .root => 0 ≤ x.tmp 0
  | _ => True

inductive Test where
  | short (a : Lane) (k : Fin 5)
  | le (i j : Fin 4)
  | zero
  | negative

def Test.run (c : Test) (x : File) : Bool :=
  match c with
  | .short a k => decide (x.top a < k.val)
  | .le i j => decide (x.tmp i ≤ x.tmp j)
  | .zero => decide (x.tmp 0 = 0)
  | .negative => decide (x.tmp 0 < 0)

inductive Block where
  | jump (pc : ℕ)
  | exec (op : Atom) (tail : Block)
  | branch (c : Test) (yes no : Block)

def Block.eval (c : Block) (x : File) : ℕ × File :=
  match c with
  | .jump pc => (pc,x)
  | .exec op tail => tail.eval (op.act x)
  | .branch c yes no => if c.run x then yes.eval x else no.eval x

def Block.Safe (c : Block) (b : ℕ) (x : File) : Prop :=
  match c with
  | .jump _ => x.Fits b
  | .exec op tail => x.Fits b ∧ op.Safe b x ∧ tail.Safe b (op.act x)
  | .branch c yes no => if c.run x then yes.Safe b x else no.Safe b x

def Block.height (c : Block) : ℕ :=
  match c with
  | .jump _ => 1
  | .exec _ tail => 1 + tail.height
  | .branch _ yes no => 1 + max yes.height no.height

abbrev Program := List Block

theorem Block.Safe.fits {c : Block} {b : ℕ} {x : File} (h : c.Safe b x) : x.Fits b := by
  induction c with
  | jump _ => exact h
  | exec _ _ _ => exact h.1
  | branch c yes no hy hn =>
    simp only [Block.Safe] at h
    split at h
    · exact hy h
    · exact hn h

end
end Lumii.Driver.Addressed.Primitive
