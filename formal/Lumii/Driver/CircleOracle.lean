import Lumii.Driver.Composition
import Lumii.Driver.Invoke

/-! A planar oracle accepts any order and returns a point, its exact score
and empty tapes. The quadratic program realizes this interface. -/

namespace Lumii.Driver

open Lumii.PlaneCut Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite
  Lumii.PlaneCut.Ram.Scan Lumii.SphereChart

def CircleOracle (M : Machine) (T S : ℕ → ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] (z : I → Plane) (q w v : I → ℝ),
    (∀ i, 0 < q i) → (∀ i, 0 ≤ w i ∧ 0 ≤ v i) →
    ∀ L : List Input.Row, L.Perm (MachineCircles.tape z q w v) →
    ∃ p : Plane × ℝ, p.2 = CapTransfer.circleScore z q w v p.1 ∧
      (∀ x, CapTransfer.circleScore z q w v x ≤ p.2) ∧
      RunsOn M ⟨[],rows L,[],[]⟩ ⟨words p,[],[],[]⟩
        (T (Fintype.card I)) (S (Fintype.card I))

theorem quadratic_oracle :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      CircleOracle M (fun m => C*(m+1)^2) (fun m => C*(m+1)) := by
  refine ⟨close (call Fast.solver), max MachineCircles.clock Fast.words + 31,
    Nat.add_pos_right _ (by decide : 0 < (31 : ℕ)), ?_⟩
  intro I _ z q w v hp hn L hl
  obtain ⟨he, hmax⟩ := MachineCircles.answer_spec z q w v hp hn
  refine ⟨MachineCircles.answer z q w v, he, hmax, ?_⟩
  have h := invoke_run Fast.solver L (MachineCircles.answer z q w v)
    (MachineCircles.clock * (Fintype.card I + 1)^2)
    (Fast.words * (Fintype.card I + 1)) []
    (clean_exit z q w v hp hn hl) (MachineCircles.deadline_spec z q w v hp hn hl).2
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at h
  refine close_run (h.mono ?_ ?_)
  · dsimp only
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _))
      (Nat.le_mul_of_pos_right _ (by positivity))
  · dsimp only
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_right _ _))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end Lumii.Driver
