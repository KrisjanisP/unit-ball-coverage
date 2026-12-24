import Lumii.Driver.Transfer

/-!
The same transferred machine handles a single zero-radius disk at
any point and the empty input. Only the two exact query sizes occur
in these bounds, without monotonicity of either oracle budget.
-/

open Lumii.Driver Lumii.PlaneCut.Ram.Scan Lumii.Reduction
open scoped Classical

namespace MaxCover.OracleSpec
noncomputable section

theorem singleton {P : Machine} {T S : ℕ → ℕ} (hP : CircleOracle P T S) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      (∀ p : Vec 2, RunsOn M (start () (fun _ : Fin 1 => (p,(0:ℝ),true,(1:ℝ))))
        (finish p 1 ([0] : List (Fin 1))) (C * (T 2 + sortCost 1)) (S 2 + C * 2)) ∧
      ∀ q : Fin 0 → Vec 2, ∃ x : Vec 2,
        RunsOn M (start () (fun i => (q i,(0:ℝ),true,(1:ℝ))))
          (finish x 0 ([] : List (Fin 0))) (C * (T 0 + sortCost 0)) (S 0 + C) := by
  obtain ⟨M,C,hC,h⟩ := signed_transfer 2 le_rfl @hP
  refine ⟨M,C,hC,fun p => ?_,fun q => ?_⟩
  · let z := fun _ : Fin 1 => p
    let r := fun _ : Fin 1 => (0:ℝ)
    let s := fun _ : Fin 1 => true
    let w := fun _ : Fin 1 => (1:ℝ)
    obtain ⟨x,hopt,hrun⟩ := h 1 z r s w (fun _ => le_rfl) (fun _ => zero_le_one)
    have val (y : Vec 2) : balls z r s w y = if y = p then 1 else 0 := by
      simp [balls,ballHit,z,r,s,w]
    have hx : x = p := by
      by_contra hne
      have hle := hopt p
      rw [val,val,ite_eq_left rfl,ite_eq_right hne] at hle
      norm_num at hle
    have labels : (List.finRange 1).filter (hits z r s p) = [0] := by
      rw [show List.finRange 1 = [0] by decide]
      simp [hits,ballHit,z,r,s]
    rw [hx,val,ite_eq_left rfl,labels] at hrun
    simpa only [Nat.sub_self,pow_zero,Nat.mul_one] using hrun
  · obtain ⟨x,_,hrun⟩ := h 0 q (fun _ => 0) (fun _ => true) (fun _ => 1)
      (fun _ => le_rfl) (fun _ => zero_le_one)
    exact ⟨x,by simpa [balls] using hrun⟩

end
end MaxCover.OracleSpec
