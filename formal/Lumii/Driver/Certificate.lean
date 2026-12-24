import Lumii.Driver.Incidence
import Lumii.Lens.Equations

/-!
The hyperplane certificate is stated in the original integer coordinates.
All labels satisfying the returned equation appear on the output tape.
The count and the decision flag are also materialized on the machine.
-/

open Lumii.Reduction Lumii.Lens.Elimination
open Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver
noncomputable section
open scoped Classical

variable {D n : ℕ}

def incident (p : Fin n → Fin D → ℤ) (u : Equation D) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∑ j, u.1 j * (p i j : ℝ) = u.2

def certificate (u : Equation D) (I : Finset (Fin n)) (b : Bool) : Stacks :=
  ⟨words (u.1,u.2,(I.card:ℝ),b),indices (fun i => decide (i ∈ I)),[],[]⟩

def HyperplaneSolver (D : ℕ) (M : Machine) (T S : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (p : Fin n → Fin D → ℤ), Function.Injective p →
    ∃ (u : Equation D) (b : Bool), u.1 ≠ 0 ∧
      (incident p u).card = Lens.incidence p ∧ decision p b ∧
      RunsOn M (start () (points p)) (certificate u (incident p u) b) (T n) (S n)

end
end Lumii.Driver
