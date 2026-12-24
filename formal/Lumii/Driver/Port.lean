import Lumii.Driver.ArrayRun

/-!
A finite data array with one port. A request depends on the fixed ROM
and controller only. One tick reads one word into the buffer, commits
an instruction with at most one write, or holds at exit. An invalid
address would stall; the simulation proves that none is requested.
-/

open Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver.Addressed
noncomputable section

structure Control where
  pc : ℕ
  reg : Reg
  top : Lane → ℕ
  buf : List ℝ

inductive Request where
  | hold
  | read (i : ℕ)
  | commit (next : Control) (write : Option (ℕ × ℝ))

def issue (op : Ins) (x : Control) : Request :=
  let a := src op
  let k := count op (x.top a)
  if x.buf.length < k then
    .read (cell a (x.top a - 1 - x.buf.length))
  else
    let c := evaluate op x.pc x.reg x.buf
    let t := Function.update x.top a (x.top a - k)
    match c.out with
    | none => .commit ⟨c.pc,c.reg,t,[]⟩ none
    | some (l,v) => .commit ⟨c.pc,c.reg,Function.update t l (t l + 1),[]⟩
        (some (cell l (t l),v))

def request (M : Machine) (x : Control) : Request :=
  match M.rom[x.pc]? with
  | none => .hold
  | some op => issue op x

def Request.Valid (b : ℕ) : Request → Prop
  | .read i | .commit _ (some (i,_)) => i < 4*b
  | _ => True

structure Port (b : ℕ) where
  ctl : Control
  mem : Fin (4*b) → ℝ

namespace Port

variable {b : ℕ}

def respond (x : Port b) : Request → Port b
  | .hold => x
  | .read i =>
    if h : i < 4*b then
      {x with ctl := {x.ctl with buf := x.ctl.buf ++ [x.mem ⟨i,h⟩]}}
    else x
  | .commit c none => ⟨c,x.mem⟩
  | .commit c (some (i,v)) =>
    if h : i < 4*b then ⟨c,Function.update x.mem ⟨i,h⟩ v⟩ else x

def tick (M : Machine) (x : Port b) := x.respond (request M x.ctl)

def Safe (M : Machine) (x : Port b) : Prop :=
  x.ctl.buf.length ≤ 4 ∧ (∀ a, x.ctl.top a ≤ b) ∧ (request M x.ctl).Valid b

/-- Snapshot at an instruction boundary or after reading a prefix.
Only the representation proof uses an unbounded memory function. -/
def image (b : ℕ) (x : State) (buf : List ℝ) : Port b :=
  ⟨⟨x.pc,x.reg,x.bank.top,buf⟩,fun i => x.bank.mem i.val⟩

def extend (x : Port b) : State :=
  ⟨x.ctl.pc,x.ctl.reg,⟨x.ctl.top,fun i => if h : i < 4*b then x.mem ⟨i,h⟩ else 0⟩⟩

def Represents (x : Port b) (y : Mem) : Prop :=
  x.ctl.buf = [] ∧ x.extend.Fits b ∧ x.extend.decode = view y

end Port
end
end Lumii.Driver.Addressed
