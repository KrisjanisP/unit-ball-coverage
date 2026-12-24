import Lumii.PlaneCut.Reduce.Tune
import Lumii.PlaneCut.Reduce.Capacity

/-! Compute the numerical parameters for unrolling from the catalogue bounds alone. -/

namespace Lumii.PlaneCut.Ram.Unroll

private def scale (A h : ℕ) := 2 * (Reduce.cutoff A h + 128^4)

private def envelope (A h : ℕ) := A * (1 + scale A h)^h

private def power (A h ρ : ℕ) := Nat.log 2 (4 * (envelope A h * ρ^(4*h))) + 1

private def good (A h v : ℕ) : Prop :=
  2 ≤ 2^v ∧ Reduce.accepts (2^v) (power A h (2^v))

private instance (A h : ℕ) : DecidablePred (good A h) :=
  fun _ => by unfold good Reduce.accepts; dsimp only; infer_instance

private theorem terminates (A h : ℕ) : ∃ v, good A h v := by
  let C : Reduce.Catalogue Unit :=
    { query := fun _ => False
      masks := fun _ => ∅
      A := A
      h := h
      size := fun _ => Nat.zero_le _
      covers := fun _ _ hE => hE.elim }
  exact C.terminates

/-- Return the first accepted dyadic ratio, its draw budget, and its root capacity exponent. -/
def tune (A h : ℕ) : ℕ × ℕ × ℕ :=
  let ρ := 2 ^ Nat.find (terminates A h)
  (ρ, power A h ρ, Nat.clog 2 (Reduce.cutoff A h + (128 * ρ)^4))

theorem tune_spec {K : Type} (C : Reduce.Catalogue K) :
    tune C.A C.h = (C.tune.ρ, C.tune.j, C.rootExp C.tune.ρ) := by
  have hv : Nat.find (terminates C.A C.h) = Nat.find C.terminates :=
    le_antisymm
      (Nat.find_min' _ (show good C.A C.h (Nat.find C.terminates) from
        Nat.find_spec C.terminates))
      (Nat.find_min' _ (show C.good (Nat.find (terminates C.A C.h)) from
        Nat.find_spec (terminates C.A C.h)))
  unfold tune Reduce.Catalogue.tune
  rw [hv]
  rfl

end Lumii.PlaneCut.Ram.Unroll
