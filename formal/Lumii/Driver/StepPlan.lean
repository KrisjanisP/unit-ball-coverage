import Lumii.Driver.Run

/-!
One instruction reads a prefix of one stack and writes at most one
word. A lane is either the operand stack or one of the three tapes.
Failing the arity check consumes no words. Only an empty tape pop
branches in this case. Scalar operations use the existing guards.
-/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver.Addressed
noncomputable section

abbrev Lane := Option (Fin 3)
abbrev Reg := Fin 15 → ℝ
abbrev Output := Option (Lane × ℝ)

def src : Ins → Lane
  | .pop a _ => some a
  | _ => none

def need : Ins → ℕ
  | .scalar (.load _) | .scalar .zero | .scalar .one | .jump _ => 0
  | .scalar .root | .save _ | .push _ | .pop _ _ => 1
  | .scalar .le => 4
  | _ => 2

def count (op : Ins) (n : ℕ) := if need op ≤ n then need op else 0

theorem count_le (op : Ins) (n : ℕ) : count op n ≤ n ∧ count op n ≤ 4 := by
  have : need op ≤ 4 := by
    cases op with
    | scalar i => cases i <;> norm_num [need]
    | _ => norm_num [need]
  unfold count
  split <;> omega

structure Change where
  pc : ℕ
  reg : Reg
  out : Output

/-- The input list consists of the words at the requested addresses,
in order from the top. Its length is at most four. -/
def evaluate (op : Ins) (pc : ℕ) (r : Reg) (l : List ℝ) : Change :=
  let stall : Change := ⟨pc,r,none⟩
  match op, l with
  | .scalar i, _ =>
    match run r [i] l with
    | some [v] => ⟨pc+1,r,some (none,v)⟩
    | _ => stall
  | .save i, [v] => ⟨pc+1,Function.update r i v,none⟩
  | .push a, [v] => ⟨pc+1,r,some (some a,v)⟩
  | .pop _ _, [v] => ⟨pc+1,r,some (none,v)⟩
  | .pop _ j, [] => ⟨j,r,none⟩
  | .branch j, [b,a] => ⟨if a ≤ b then j else pc+1,r,none⟩
  | .jump j, _ => ⟨j,r,none⟩
  | _, _ => stall

structure Logical where
  pc : ℕ
  reg : Reg
  piles : Lane → List ℝ

def view (x : Mem) : Logical :=
  ⟨x.pc,x.reg,fun a => a.elim x.data x.tape⟩

def insert (L : Lane → List ℝ) : Output → Lane → List ℝ
  | none => L
  | some (a,v) => Function.update L a (v :: L a)

def logicalAct (op : Ins) (x : Logical) : Logical :=
  let a := src op
  let L := x.piles a
  let k := count op L.length
  let c := evaluate op x.pc x.reg (L.take k)
  ⟨c.pc,c.reg,insert (Function.update x.piles a (L.drop k)) c.out⟩

end
end Lumii.Driver.Addressed
