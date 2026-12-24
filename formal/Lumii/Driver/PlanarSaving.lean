import Lumii.Driver.LogSaving
import Lumii.Driver.Hyperplane

/-! Lift planar circle-oracle logarithmic savings to arbitrary dimension
and to the hyperplane-incidence solver. -/

open Lumii.Reduction Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver

theorem LogSaving.planar {D : ℕ} (hD : 2 ≤ D) {T : ℕ → ℕ} (h : LogSaving 2 T) :
    LogSaving D (planarTime D T) := by
  have hd : LogSaving 2 (fun n => T (n * 2)) := by
    simpa only [Nat.zero_mul, Nat.add_zero] using LogSaving.transfer (le_refl 2) h 0
  rcases hd with ⟨c, _, hT⟩
  refine ⟨c + 8, by omega, fun n => ?_⟩
  have hsort : sortCost n * (Nat.clog 2 n + 1) ≤ 8 * (n + 1) ^ 2 := by
    calc
      sortCost n * (Nat.clog 2 n + 1)
          = (n + 1) * (Nat.clog 2 n + 1) ^ 2 := by
            unfold sortCost
            rw [Nat.mul_assoc, ← Nat.pow_two]
      _ ≤ (n + 1) * (8 * (n + 1)) := Nat.mul_le_mul_left (n + 1) (clog_square n)
      _ = 8 * (n + 1) ^ 2 := by ring
  have hdeg : 2 + (D - 2) = D := by omega
  calc
    planarTime D T n * (Nat.clog 2 n + 1)
        = (T (n * 2) + sortCost n) * (Nat.clog 2 n + 1) * (n + 1) ^ (D - 2) := by
          unfold planarTime
          exact Nat.mul_right_comm _ _ _
    _ = (T (n * 2) * (Nat.clog 2 n + 1) + sortCost n * (Nat.clog 2 n + 1)) *
          (n + 1) ^ (D - 2) := by
          rw [Nat.add_mul]
    _ ≤ (c * (n + 1) ^ 2 + 8 * (n + 1) ^ 2) * (n + 1) ^ (D - 2) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add (hT n) hsort)
    _ = (c + 8) * (n + 1) ^ D := by
          rw [← Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, hdeg]

theorem circle_log {D : ℕ} (hd : 2 ≤ D) {P : Machine} {T S : ℕ → ℕ}
    (hp : CircleOracle P T S) (ht : LogSaving 2 T) :
    (BudgetSolver D (planarTime D T) (fun n => S (n*2)) ∧ LogSaving D (planarTime D T)) ∧
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      LogSaving D (fun n => C * planarTime D T (n*2)) ∧
      HyperplaneSolver D M (fun n => C * planarTime D T (n*2)) (fun n => S (n*4) + C * (n+1)) := by
  have hpl : LogSaving D (planarTime D T) := LogSaving.planar hd ht
  have h2 : LogSaving D (fun n => planarTime D T (n * 2)) := by
    simpa only [Nat.zero_mul, Nat.add_zero] using LogSaving.transfer hd hpl 0
  obtain ⟨M, C, hC, hM⟩ := circle_hyperplane hd @hp
  exact ⟨⟨signed_transfer D hd @hp, hpl⟩, M, C, hC, LogSaving.scale h2 C, hM⟩

end Lumii.Driver
