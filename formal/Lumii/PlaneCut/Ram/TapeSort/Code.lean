import Lumii.PlaneCut.Ram.Rewrite
import Lumii.PlaneCut.Sort.Merge

/-!
Merge sort on six-word records. Tape 0 starts and ends with the run.
First sort the right half while the left half is parked on tape 2.
Restore the left half on top of the sorted right half and sort it.
Then move it to tape 1 via tape 2, merge onto tape 2 in reverse order,
and restore to tape 0. All run boundaries are given by counters: tape
suffixes may contain unrelated data.
-/

namespace Lumii.PlaneCut.Ram.TapeSort
noncomputable section
open Rewrite

inductive Label
  | enter | split | take | ret | rightDone | leftCall | leftDone
  | unpack | unpackOne | spill | spillOne | invert | invertOne
  | merge | first | second | both | done
  deriving DecidableEq

def labels : List Label := [.enter,.split,.take,.ret,.rightDone,.leftCall,.leftDone,
  .unpack,.unpackOne,.spill,.spillOne,.invert,.invertOne,.merge,.first,.second,.both]

def live (i : Label) := i ≠ .done

abbrev E := Expr 12

def compareWires : Fin 12 → Expr 14 :=
  ![.load 5,.load 4,.load 3,.load 2,.load 1,.load 0,
    .load 8,.load 9,.load 10,.load 11,.load 12,.load 13]

def plain {n : ℕ} (j : Label) (d : List (Expr n)) : Tree Label n := .send j ⟨d,[],[],[]⟩

def rules (p : E) : Label → Rule Label
  | .enter =>
    ⟨1,0,0,0,.test (.weak (.load 0) .one) (plain .ret []) (plain .split [.zero,.load 0])⟩
  | .split =>
    ⟨2,0,0,0,.test (.weak (.load 0) (.load 1))
      (plain .enter [.load 0,.one,.load 1,.load 0]) (plain .take [.load 1,.load 0])⟩
  | .take =>
    ⟨2,6,0,0,.send .split ⟨[.add (.load 1) .one,.sub (.load 0) .one],[],[],
      [.load 2,.load 3,.load 4,.load 5,.load 6,.load 7]⟩⟩
  | .ret =>
    ⟨1,0,0,0,.test (.weak (.load 0) .zero) (plain .done [])
      (.test (.weak (.load 0) .one) (plain .rightDone []) (plain .leftDone []))⟩
  | .rightDone => ⟨2,0,0,0,plain .unpack [.load 1,.one,.load 1,.load 0]⟩
  | .leftCall => ⟨2,0,0,0,plain .enter [.load 1,.add .one .one,.load 1,.load 0]⟩
  | .leftDone => ⟨2,0,0,0,plain .spill
      [.load 1,.load 1,.load 1,.load 0,.add (.load 1) (.load 0),.zero]⟩
  | .unpack =>
    ⟨2,0,0,0,.test (.weak (.load 1) .zero)
      (.test (.weak (.load 0) .zero) (plain .ret []) (plain .leftCall []))
      (plain .unpackOne [.load 1,.load 0])⟩
  | .unpackOne => ⟨1,0,0,6,.send .unpack
      ⟨[.sub (.load 6) .one],[.load 5,.load 4,.load 3,.load 2,.load 1,.load 0],[],[]⟩⟩
  | .spill => ⟨1,0,0,0,.test (.weak (.load 0) .zero) (plain .invert [])
      (plain .spillOne [.load 0])⟩
  | .spillOne => ⟨1,6,0,0,.send .spill ⟨[.sub (.load 0) .one],[],[],
      [.load 1,.load 2,.load 3,.load 4,.load 5,.load 6]⟩⟩
  | .invert => ⟨1,0,0,0,.test (.weak (.load 0) .zero) (plain .merge [])
      (plain .invertOne [.load 0])⟩
  | .invertOne => ⟨1,0,0,6,.send .invert
      ⟨[.sub (.load 6) .one],[],[.load 5,.load 4,.load 3,.load 2,.load 1,.load 0],[]⟩⟩
  | .merge =>
    ⟨2,0,0,0,.test (.weak (.load 1) .zero)
      (.test (.weak (.load 0) .zero) (plain .unpack []) (plain .second [.load 1,.load 0]))
      (.test (.weak (.load 0) .zero) (plain .first [.load 1,.load 0]) (plain .both [.load 1,.load 0]))⟩
  | .first => ⟨2,0,6,0,.send .merge
      ⟨[.sub (.load 7) .one,.load 6],[],[],[.load 5,.load 4,.load 3,.load 2,.load 1,.load 0]⟩⟩
  | .second => ⟨2,6,0,0,.send .merge
      ⟨[.load 1,.sub (.load 0) .one],[],[],[.load 2,.load 3,.load 4,.load 5,.load 6,.load 7]⟩⟩
  | .both =>
    let l : List (Expr 14) := [.load 5,.load 4,.load 3,.load 2,.load 1,.load 0]
    let r : List (Expr 14) := [.load 8,.load 9,.load 10,.load 11,.load 12,.load 13]
    ⟨2,6,6,0,.test (p.plug compareWires)
      (.send .merge ⟨[.sub (.load 7) .one,.load 6],r,[],l⟩)
      (.send .merge ⟨[.load 7,.sub (.load 6) .one],[],l,r⟩)⟩
  | .done => ⟨0,0,0,0,plain .done []⟩

abbrev Run (p : E) := Exec (rules p) live

variable {α : Type}

def Computes (p : E) (f : α → Fin 6 → ℝ) (le : α → α → Bool) :=
  ∀ x y, p.yes (Fin.append (f x) (f y)) ↔ le x y = true

def stack (d x y z : List ℝ) : Stacks := ⟨d,x,y,z⟩

theorem stack_size (d x y z : List ℝ) :
    (stack d x y z).size = d.length+x.length+y.length+z.length := rfl

theorem flat_cons (f : α → Fin 6 → ℝ) (x : α) (L : List α) :
    flatten f (x::L) = List.ofFn (f x) ++ flatten f L := rfl

theorem flat_append (f : α → Fin 6 → ℝ) (L R : List α) :
    flatten f (L++R) = flatten f L ++ flatten f R := List.flatMap_append

theorem flat_nil (f : α → Fin 6 → ℝ) : flatten f [] = [] := rfl

theorem atom {p : E} {i j : Label} (x y s : Stacks) (hi : live i)
    (hx : (rules p i).matchesInput x) (he : (rules p i).eval x = (j,y)) :
    Run p i (x.join s) j (y.join s) 1 (x.join s).size :=
  Exec.step hi x y s hx he

theorem weak_branch {n : ℕ} (x y : Expr n) (v : Fin n → ℝ) :
    1 ≤ (x.weak y).val v ↔ x.val v ≤ y.val v := Expr.yes_weak x y v

theorem enter_split (p : E) (n : ℕ) (hn : 1 < n) (s L A S : List ℝ) :
    Run p .enter (stack ((n:ℝ)::s) L A S) .split (stack (0::(n:ℝ)::s) L A S)
      1 (1+s.length+L.length+A.length+S.length) := by
  have he : ¬ (n:ℝ) ≤ 1 := not_le.mpr (by exact_mod_cast hn)
  have h := atom (p := p) (i := .enter) (j := .split)
    (stack [n] [] [] []) (stack [0,n] [] [] []) (stack s L A S)
    (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ (by
      simp only [Rule.eval,rules,Tree.eval,weak_branch]
      split
      · rename_i h; exact (he h).elim
      · rfl)
  refine h.mono le_rfl ?_
  change (s.length+1)+L.length+A.length+S.length ≤ _
  omega

end
end Lumii.PlaneCut.Ram.TapeSort
