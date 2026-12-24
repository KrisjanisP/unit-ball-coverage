import Lumii.Driver.PortRun
import Lumii.Driver.SignedSchedule

/-!
The original placement programs run with a finite data array and a
single data access per tick. The factor of four in the array size
is explicit in the type of `Port`. Loading and exporting the data
are separate from executing the program on that layout.
-/

open Lumii.PlaneCut.Ram.Scan Lumii.Reduction Lumii.ScoreBound

namespace Lumii.Driver.Addressed
noncomputable section

theorem unit_ball (D : ℕ) (hD : 2 ≤ D) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p : Fin n → Vec D), ∃ x : Vec D,
        (∀ y, (covered p y).length ≤ (covered p x).length) ∧
          Port.Runs M (start () p) (finish x ((covered p x).length:ℝ) (covered p x))
            (5 * (C * (n+1)^D)) (C * (n+1)) := by
  obtain ⟨M,C,hC,h⟩ := unit_ball_machine D hD
  refine ⟨M,C,hC,fun n p => ?_⟩
  obtain ⟨x,hx,hr⟩ := h n p
  exact ⟨x,hx,Port.single_access hr⟩

/-- In the weighted problem the finite array program still returns
the precise script-selected winner, even on ties. -/
theorem signed_ball (D : ℕ) (hD : 2 ≤ D) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p : Fin n → Vec D) (r : Fin n → ℝ) (s : Fin n → Bool),
        (∀ i, 0 ≤ r i) →
        ∃ (Q : WeightScript.Code (Vec D) (Fin n)) (F : Finset (Score (Fin n))),
          F.card ≤ Q.cost ∧ Q.cost ≤ C * (n + 1) ^ D ∧
          (∀ f ∈ F, ∃ g : (Fin n → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
          ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
            let z := Q.run w 0 (0, -1)
            z.2 = balls p r s w z.1 ∧
            (∀ y, balls p r s w y ≤ z.2) ∧
            Port.Runs M (start () (fun i => (p i, r i, s i, w i)))
              (finish z.1 z.2 ((List.finRange n).filter (hits p r s z.1)))
              (5 * (C * (n + 1) ^ D)) (C * (n + 1)) ∧
            (∀ f ∈ F, f w ≤ z.2) ∧ (∃ f ∈ F, f w = z.2) := by
  obtain ⟨M,C,hC,h⟩ := linear_signed_ball_machine D hD
  refine ⟨M,C,hC,fun n p r s hr => ?_⟩
  obtain ⟨Q,F,hF,hQ,hl,hsol⟩ := h n p r s hr
  refine ⟨Q,F,hF,hQ,hl,fun w hw => ?_⟩
  obtain ⟨he,hopt,hrun,hs⟩ := hsol w hw
  exact ⟨he,hopt,Port.single_access hrun,hs⟩

end
end Lumii.Driver.Addressed
