import Lumii.Driver.DoubleTest
import Lumii.Driver.EquationScan

/-! Recover a hyperplane equation from the centre returned by the unit-ball solver. -/

open Lumii.Reduction Lumii.Lens.Elimination Lumii.PlaneCut.Ram

namespace Lumii.Driver
noncomputable section

theorem recover_plane {D : ℕ} (hd : 2 ≤ D) :
    ∃ (A : Part) (C : ℕ), ∀ (n : ℕ) (p : Fin n → Fin D → ℤ) (x : Vec D),
      let J := Lens.doubles (Lens.targets hd (Lens.height p) p) x
      A.Runs (start x (points p))
        (start (solve (points p) (fun i => decide (i ∈ J))) (points p))
        (C*(n+1)) (C*(n+1)) := by
  let X := Σ n : ℕ, (Fin n → Fin D → ℤ) × Vec D
  let m : X → ℕ := fun z => z.1
  let p : (z : X) → Fin (m z) → Fin D → ℤ := fun z => z.2.1
  let y : X → Vec D := fun z => z.2.2
  let U : X → ℝ := fun z => (Lens.height (p z) : ℝ)
  let keep : (z : X) → Fin (m z) → Bool := fun z i =>
    decide (i ∈ Lens.doubles (Lens.targets hd (Lens.height (p z)) (p z)) (y z))
  have hH : Computes 1 y (tape (order m) (fun z => points (p z))) U :=
    (computeHeight (order m) (order_all m) p).before (Circuit.unit y)
  have hS : Computes 1 (fun z => (y z, U z)) (tape (order m) (fun z => points (p z)))
      (fun z => solve (points (p z)) (keep z)) :=
    equation_scan (fun z => (y z, U z)) (fun z => points (p z)) keep (double_test hd p y)
  obtain ⟨A, C, h⟩ := hH.bind hS
  refine ⟨A, C, fun n q x => ?_⟩
  simpa only [len, layout, frame, start, order, tape, m, p, y, keep,
    List.length_map, List.length_finRange, List.append_nil, List.length_nil,
    Nat.add_zero, pow_one] using h ⟨n, q, x⟩ []

end
end Lumii.Driver
