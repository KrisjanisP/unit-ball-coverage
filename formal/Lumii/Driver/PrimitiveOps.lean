import Lumii.Driver.Primitive

/-!
Lower one addressed instruction to a block. Read the operands in top-first
order. A failed arity test bypasses every read and write, and the scalar
guards bypass the corresponding partial arithmetic operations.
-/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver.Addressed.Primitive
noncomputable section

def readWord (a : Lane) (i : Fin 4) (c : Block) : Block :=
  .exec (.dec a) (.exec (.base a) (.exec (.offset a) (.exec (.read i) c)))

def fetch (a : Lane) : ℕ → Block → Block
  | 0, c => c
  | k+1, c => fetch a k (readWord a (Fin.ofNat 4 k) c)

def pushWord (a : Lane) (i : Fin 4) (pc : ℕ) : Block :=
  .exec (.base a) (.exec (.offset a) (.exec (.write i) (.exec (.inc a) (.jump pc))))

def result (pc : ℕ) (op : Atom) : Block :=
  .exec op (pushWord none 0 (pc+1))

def finishOp (pc : ℕ) : Ins → Block
  | .scalar (.load i) => result pc (.load i)
  | .scalar .zero => result pc .zero
  | .scalar .one => result pc .one
  | .scalar .add => result pc .add
  | .scalar .sub => result pc .sub
  | .scalar .mul => result pc .mul
  | .scalar .div => .branch .zero (result pc .zero) (result pc .div)
  | .scalar .root => .branch .negative (result pc .zero) (result pc .root)
  | .scalar .le => .branch (.le 3 2) (pushWord none 1 (pc+1)) (pushWord none 0 (pc+1))
  | .save i => .exec (.save i) (.jump (pc+1))
  | .push a => pushWord (some a) 0 (pc+1)
  | .pop _ _ => pushWord none 0 (pc+1)
  | .branch j => .branch (.le 1 0) (.jump j) (.jump (pc+1))
  | .jump j => .jump j

def fallback (pc : ℕ) : Ins → ℕ
  | .pop _ j => j
  | _ => pc

theorem need_lt (op : Ins) : need op < 5 := by
  cases op with
  | scalar i => cases i <;> simp [need]
  | _ => simp [need]

def emit (pc : ℕ) (op : Ins) : Block :=
  .branch (.short (src op) ⟨need op,need_lt op⟩) (.jump (fallback pc op))
    (fetch (src op) (need op) (finishOp pc op))

theorem emit_height (pc : ℕ) (op : Ins) : (emit pc op).height ≤ 23 := by
  cases op
  case' scalar i => cases i
  all_goals
    simp only [emit,need,fetch,finishOp,result,pushWord,readWord,Block.height]
    decide

end
end Lumii.Driver.Addressed.Primitive
