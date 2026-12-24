import Lumii.Reduction.Rim

/-!
Finding an equation through a selected set of points. Each column stores a
normal and a constant. Start with the coordinate basis for equations. On a
selected row, use the first column with nonzero residual to eliminate the
residual in every column. If there is no such column, division by zero
returns zero and the update is the identity.
-/

open Lumii.Reduction
open scoped InnerProductSpace

namespace Lumii.Lens.Elimination
noncomputable section
open scoped Classical

abbrev Equation (d : ℕ) := Vec d × ℝ

structure Columns (d : ℕ) where
  get : Fin (d+1) → Equation d

variable {d n : ℕ}

def initial (d : ℕ) : Columns d :=
  ⟨Fin.cases (0, 1) (fun j => (EuclideanSpace.single j (1 : ℝ), 0))⟩

def residual (x : Vec d) (u : Equation d) : ℝ := ⟪u.1, x⟫_ℝ - u.2

def pick (M : Columns d) (r : Equation d → ℝ) : Equation d :=
  (List.finRange (d+1)).foldr (fun j u => if r (M.get j) = 0 then u else M.get j) 0

def eliminate (M : Columns d) (x : Vec d) : Columns d :=
  let r := residual x
  let v := pick M r
  ⟨fun j => M.get j - (r (M.get j) / r v) • v⟩

def update (p : Fin n → Vec d) (keep : Fin n → Bool) (M : Columns d) (i : Fin n) :=
  if keep i then eliminate M (p i) else M

def solve (p : Fin n → Vec d) (keep : Fin n → Bool) : Equation d :=
  pick ((List.finRange n).foldl (update p keep) (initial d)) (fun v => ‖v.1‖)

end
end Lumii.Lens.Elimination
