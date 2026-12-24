import Lumii.PlaneCut.Ram.Wide

/-!
Fixed-prefix rules for the four stacks of the device. Each rule
examines a fixed number of leading words. Its successors, fields and
branch conditions are finite syntax. Input and output widths can vary
between rules. Registers are scratch.
-/

namespace Lumii.PlaneCut.Ram.Rewrite
noncomputable section
open Device Scan

structure Quad (α : Type) where
  data : List α
  left : List α
  right : List α
  aux : List α

abbrev Stacks := Quad ℝ

namespace Quad
variable {α β : Type}

def map (f : α → β) (u : Quad α) : Quad β :=
  ⟨u.data.map f,u.left.map f,u.right.map f,u.aux.map f⟩

def join (u s : Quad α) : Quad α :=
  ⟨u.data ++ s.data,u.left ++ s.left,u.right ++ s.right,u.aux ++ s.aux⟩

def size (u : Quad α) := u.data.length+u.left.length+u.right.length+u.aux.length

def collect (u : Quad α) :=
  u.aux.reverse ++ (u.right.reverse ++ (u.data.reverse ++ u.left))

def distribute (u : Quad α) :=
  u.left.reverse ++ (u.right.reverse ++ (u.aux.reverse ++ u.data))

def store (u : Stacks) (p : ℕ) (v : Fin 15 → ℝ) :=
  mem p v u.data u.left u.right u.aux

theorem width (u : Stacks) (p : ℕ) (v : Fin 15 → ℝ) :
    (u.store p v).width = 20+u.size := by
  rw [store,mem_width,size]; omega

theorem collect_length (u : Quad α) : u.collect.length = u.size := by
  simp only [collect,size,List.length_append,List.length_reverse]; omega

theorem map_distribute (f : α → β) (u : Quad α) :
    u.distribute.map f = (u.map f).distribute := by
  simp only [map,distribute,List.map_append,List.map_reverse]

def inputs (u : Stacks) (n : ℕ) (i : Fin n) : ℝ := u.collect[i.val]?.getD 0

theorem inputs_eq (u : Stacks) {n : ℕ} (h : u.size = n) :
    List.ofFn (u.inputs n) = u.collect := by
  subst n
  rw [← u.collect_length]
  have he : u.inputs u.collect.length = u.collect.get := by
    funext j
    simp [inputs]
  rw [he,List.ofFn_get]

end Quad

inductive Tree (ι : Type) (n : ℕ) where
  | send (label : ι) (out : Quad (Expr n))
  | test (guard : Expr n) (yes no : Tree ι n)

variable {ι : Type} {n : ℕ}

def Tree.eval (v : Fin n → ℝ) : Tree ι n → ι × Stacks
  | .send j u => (j,u.map (fun e => e.val v))
  | .test g y z => if 1 ≤ g.val v then y.eval v else z.eval v

structure Rule (ι : Type) where
  d : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  tree : Tree ι (d+x+y+z)

def Rule.matchesInput (r : Rule ι) (u : Stacks) : Prop :=
  u.data.length = r.d ∧ u.left.length = r.x ∧ u.right.length = r.y ∧ u.aux.length = r.z

def Rule.eval (r : Rule ι) (u : Stacks) := r.tree.eval (u.inputs _)

/-- Every step supplies the actual prefixes, including in the case
of a logically empty run above nonempty caller data. The word bound
is on source states; the compiler adds its constant per-step reserve. -/
inductive Exec (rules : ι → Rule ι) (live : ι → Prop) :
    ι → Stacks → ι → Stacks → ℕ → ℕ → Prop where
  | step {i j : ι} (h : live i) (x y s : Stacks)
      (hx : (rules i).matchesInput x) (he : (rules i).eval x = (j,y)) :
      Exec rules live i (x.join s) j (y.join s) 1 (x.join s).size
  | join {i j k : ι} {x y z : Stacks} {n m b c : ℕ}
      (h : Exec rules live i x j y n b) (g : Exec rules live j y k z m c) :
      Exec rules live i x k z (n+m) (max b c)
  | mono {i j : ι} {x y : Stacks} {n m b c : ℕ} (h : Exec rules live i x j y n b)
      (ht : n ≤ m) (hs : b ≤ c) : Exec rules live i x j y m c

end
end Lumii.PlaneCut.Ram.Rewrite
