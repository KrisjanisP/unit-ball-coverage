import Lumii.Driver.QueryLink
import Lumii.Driver.PairPerm
import Lumii.Driver.CircleOracle
import Lumii.Driver.Threshold

/-!
Use one call with exactly two planar rows per cap. Both wrapper blocks
and their cost constant are fixed before the choice of planar program.
-/

open Lumii.SphereChart Lumii.CapTransfer Lumii.PlaneCut Lumii.PlaneCut.Ram
open Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver
noncomputable section

def CapOracle (M : Machine) (T S : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → Space) (b w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
    ∃ z : Space × ℝ, ‖z.1‖ = 1 ∧ z.2 = capWeight a b w z.1 ∧
      (∀ x, ‖x‖ = 1 → capWeight a b w x ≤ z.2) ∧
      RunsOn M (start () (fun i => (a i,b i,w i))) ⟨words z,[],[],[]⟩ (T n) (S n)

theorem cap_oracle :
    ∃ (E D : Part) (C : ℕ), 0 < C ∧
      ∀ P T S, CircleOracle P T S →
        CapOracle (close ((E.seq (call P)).seq D))
          (fun n => T (n*2) + C * sortCost n)
          (fun n => S (n*2) + C * (n+1)) := by
  obtain ⟨E,D,C,hC,hlink⟩ := query_link
  refine ⟨E,D,C,hC,fun P T S hP n a b w hw => ?_⟩
  let A := OneCall.rotated a b
  let r := tipScale a b
  obtain ⟨hcard,hpos,hnonneg,hrec⟩ :=
    Tangent.transfer a b w (List.finRange n) (fun _ => by simp) hw
  obtain ⟨p,hpeq,hpmax,hprun⟩ :=
    hP (Tangent.center A b r) (Tangent.square A b r) (Tangent.inside A b w)
      (Tangent.exterior A b w) hpos hnonneg (queryRows a b w) (pair_perm A b w r)
  obtain ⟨hunit,hval,hopt⟩ := hrec p ⟨hpeq,hpmax⟩
  rw [hcard,Fintype.card_fin] at hprun
  exact ⟨Tangent.recover a b w r p,hunit,hval,hopt,((hlink n a b w).2 p).2 P _ _ hprun⟩

theorem quadratic_cap_oracle :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      CapOracle M (fun n => C*(n+1)^2) (fun n => C*(n+1)) := by
  obtain ⟨E,D,C₁,hC₁,hcap⟩ := cap_oracle
  obtain ⟨P,C₂,_,hP⟩ := quadratic_oracle
  refine ⟨close ((E.seq (call P)).seq D),C₂*4+C₁,by omega,fun n a b w hw => ?_⟩
  obtain ⟨z,hu,hv,hopt,hrun⟩ :=
    hcap P (fun m => C₂*(m+1)^2) (fun m => C₂*(m+1)) @hP n a b w hw
  refine ⟨z,hu,hv,hopt,hrun.mono ?_ ?_⟩ <;> dsimp only
  · have hlog : Nat.clog 2 n ≤ n :=
      Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n)).le
    have hsort : sortCost n ≤ (n+1)^2 := by
      rw [sortCost,sq]
      exact Nat.mul_le_mul_left (n+1) (Nat.succ_le_succ hlog)
    have hsq : (n*2+1)^2 ≤ 4*(n+1)^2 := by nlinarith
    rw [Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left C₂ hsq) (Nat.mul_le_mul_left C₁ hsort)
  · rw [Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left C₂ (by omega)) le_rfl

end
end Lumii.Driver
