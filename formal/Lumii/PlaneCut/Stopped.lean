import Lumii.PlaneCut.Wall.Drawing
import Lumii.PlaneCut.Reduce.Volume

/-!
The complete mathematical search using stopped walls and the constructed
sample. The bounds below count specified operations and storage; a full
real-RAM bound still requires costs for the local routines.
-/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut.Stopped
noncomputable section
open scoped Classical

def builder := Construction.builder Wall.drawing

theorem builds : Builds builder := Construction.builds (Wall.draws Construction.settings)

def solve (S : Finset Key) (inside outside : Weight) : Answer :=
  Trapezoid.solve builder S inside outside

theorem solve_spec {S : Finset Key} (hp : Positive S)
    (inside outside : Weight) (hn : ∀ k ∈ S, 0 ≤ inside k ∧ 0 ≤ outside k) :
    let r := solve S inside outside
    r.2 = realScore S inside outside r.1 ∧ ∀ x, realScore S inside outside x ≤ r.2 :=
  Trapezoid.solve_spec builds ⟨fun _ => rfl,fun _ => rfl⟩ hp inside outside hn

def indexed {α : Type*} (L : Finset α) (key : α → Key) (inside outside : α → ℝ) : Answer :=
  solve (L.image key) (groupedWeight L key inside) (groupedWeight L key outside)

/-- The solver supplies its own approximation, subdivision and candidate search. -/
theorem indexed_spec {α : Type*} (L : Finset α) (key : α → Key) (inside outside : α → ℝ)
    (hp : ∀ a ∈ L, 0 < (key a).2) (hn : ∀ a ∈ L, 0 ≤ inside a ∧ 0 ≤ outside a) :
    let r := indexed L key inside outside
    r.2 = inputScore L key inside outside r.1 ∧ ∀ x, inputScore L key inside outside x ≤ r.2 :=
  Trapezoid.indexed_spec builds ⟨fun _ => rfl,fun _ => rfl⟩ L key inside outside hp hn

variable {S : Finset Key}

theorem root_splits (hp : Positive S) (hm : builder.ρ ≤ S.card) :
    1 ≤ Nat.log builder.ρ S.card ∧ (builder.sample (builder.start S)).Nonempty :=
  Trapezoid.root_splits builds hp hm

theorem check_budget (hp : Positive S) (hs : S.Nonempty) :
    let n := Nat.log builder.ρ S.card
    builder.plan.dfsWork (Trapezoid.checks builder) n (builder.start S) ≤
      Trapezoid.workFactor builder (Trapezoid.checkFactor builder) 0 * (S.card : ℝ)^2 ∧
    builder.plan.peak (fun a => 1 + (a.active.card : ℝ)) n (builder.start S) ≤
      4 * (S.card : ℝ) :=
  ⟨Trapezoid.checks_quadratic builds hp hs,Trapezoid.active_linear builds hp hs⟩

open Trace

theorem mask_budget (hp : Positive S) (hs : S.Nonempty) (d : ℕ) :
    let n := Nat.log builder.ρ S.card
    let ρ := Construction.ratio
    builder.plan.dfsWork (fun a => catalogue.total ρ d a.active) n (builder.start S) ≤
      Trapezoid.workFactor builder (2 * catalogue.factor ρ d) (4*(catalogue.h+d)) * (S.card : ℝ)^2 ∧
    builder.plan.peak (fun a => catalogue.reserve ρ d a.active) n (builder.start S) ≤
      4 * catalogue.liveFactor ρ d * S.card :=
  Construction.mask_budget (D := Wall.drawing) builds.toDraws hp hs d

end
end Lumii.PlaneCut.Stopped
