import Lumii.Driver.LocationTransfer
import Lumii.Driver.UnitTransfer

/-! Return a hyperplane, every incident source label, the maximum
incidence and the affine-degeneracy decision. Instantiate the centre
reduction with a full unit-ball solver or a planar circle oracle. -/

open Lumii.Reduction Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver

theorem hyperplane_transfer {D : ℕ} (hd : 2 ≤ D) {P : Machine} {T S : ℕ → ℕ}
    (hp : RationalSolver D P T S) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      HyperplaneSolver D M (fun n => T (n*2)+C*(n+1)) (fun n => S (n*2)+C*(n+1)) := by
  obtain ⟨A₁, c₁, _, h₁⟩ := location_adapter D
  obtain ⟨E, A₂, c₂, hc₂, h₂⟩ := location_transfer hd
  refine ⟨close ((E.seq (call (close ((call P).seq A₁)))).seq A₂), 2 * c₁ + c₂,
    by omega, fun n p hin => ?_⟩
  obtain ⟨u, b, hu, hinc, hdec, hrun⟩ := h₂ _ _ _ (h₁ P T S hp) n p hin
  have hle : n * 2 + 1 ≤ 2 * (n + 1) := by omega
  have hm : c₁ * (n * 2 + 1) ≤ 2 * c₁ * (n + 1) := by
    calc
      c₁ * (n * 2 + 1) ≤ c₁ * (2 * (n + 1)) := Nat.mul_le_mul_left c₁ hle
      _ = 2 * c₁ * (n + 1) := by rw [← Nat.mul_assoc, Nat.mul_comm c₁ 2]
  refine ⟨u, b, hu, hinc, hdec, hrun.mono ?_ ?_⟩
  · dsimp only
    rw [Nat.add_mul, ← Nat.add_assoc]
    exact Nat.add_le_add (Nat.add_le_add_left hm _) le_rfl
  · dsimp only
    rw [Nat.add_mul, ← Nat.add_assoc]
    exact Nat.add_le_add (Nat.add_le_add_left hm _) le_rfl

theorem hyperplane_machine (D : ℕ) (hd : 2 ≤ D) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      HyperplaneSolver D M (fun n => C*(n+1)^D) (fun n => C*(n+1)) := by
  obtain ⟨P, C₁, _, hP⟩ := unit_ball_machine D hd
  have hs : RationalSolver D P (fun n => C₁ * (n + 1) ^ D) (fun n => C₁ * (n + 1)) :=
    fun n p _ _ => hP n p
  obtain ⟨M, C₂, hC₂, hM⟩ := hyperplane_transfer hd hs
  refine ⟨M, C₁ * 2 ^ D + C₂, by omega, fun n p hp => ?_⟩
  obtain ⟨u, b, hu, hinc, hdec, hrun⟩ := hM n p hp
  have h1 : n * 2 + 1 ≤ 2 * (n + 1) := by omega
  have h2 : (n * 2 + 1) ^ D ≤ 2 ^ D * (n + 1) ^ D := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left h1 D
  have h3 : n + 1 ≤ (n + 1) ^ D := Nat.le_pow (by omega)
  have h4 : 2 ≤ 2 ^ D := Nat.le_pow (by omega)
  refine ⟨u, b, hu, hinc, hdec, hrun.mono ?_ ?_⟩
  · dsimp only
    rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left C₁ h2) (Nat.mul_le_mul_left C₂ h3)
  · dsimp only
    rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left C₁ (h1.trans (Nat.mul_le_mul_right _ h4))) le_rfl

theorem circle_hyperplane {D : ℕ} (hd : 2 ≤ D) {P : Machine} {T S : ℕ → ℕ}
    (hp : CircleOracle P T S) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      HyperplaneSolver D M (fun n => C * planarTime D T (n*2)) (fun n => S (n*4)+C*(n+1)) := by
  obtain ⟨Q, K, _, hQ⟩ := unit_transfer hd @hp
  have hs : RationalSolver D Q (fun n => K * planarTime D T n)
      (fun n => S (n * 2) + K * (n + 1)) := fun n p _ _ => hQ n p
  obtain ⟨M, c, hc, hM⟩ := hyperplane_transfer hd hs
  refine ⟨M, K * 2 + c, by omega, fun n p hin => ?_⟩
  obtain ⟨u, b, hu, hinc, hdec, hrun⟩ := hM n p hin
  have h1 : n * 2 + 1 ≤ 2 * (n + 1) := by omega
  have h2 : n + 1 ≤ planarTime D T (n * 2) :=
    (by omega : n + 1 ≤ n * 2 + 1).trans (planarTime_linear D T (n * 2))
  have h4 : n * 4 = n * 2 * 2 := by omega
  refine ⟨u, b, hu, hinc, hdec, hrun.mono ?_ ?_⟩
  · dsimp only
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega : K ≤ K * 2))
      (Nat.mul_le_mul_left c h2)
  · dsimp only
    rw [h4, Nat.add_mul, ← Nat.add_assoc, Nat.mul_assoc K]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left K h1) _) le_rfl

end Lumii.Driver
