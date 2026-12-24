import Lumii.PlaneCut.Ram.Generator
import Lumii.PlaneCut.Ram.Dfs.Plots

/-!
The only local hypothesis is on the bounded final summary. The
halving program, including both catalogues and every conditional
failure count, works at all request widths.
-/

namespace Lumii.PlaneCut.Ram.Dfs
noncomputable section
open Input Device Stopped

theorem Plots.complete {q : Part} {B : ℕ} (hq : Plots program q B) :
    ∃ p C, AfterPad program p C := by
  obtain ⟨p,C,h⟩ := Generator.halver
  exact ⟨_,_,hq.afterPad (p := p) (C := C) h⟩

/-- Quantify the machine and both constants before every input choice. -/
theorem fixed_indexed {q : Part} {B : ℕ} (hq : Plots program q B) :
    ∃ (M : Device 15 2) (T W : ℝ), ∀ {α : Type*} (A : Finset α) (k : α → Key) (w v : α → ℝ)
      {L : List Row}, L.Perm (rows A k w v) →
      (∀ i ∈ A, 0 < (k i).2) → (∀ i ∈ A, 0 ≤ w i ∧ 0 ≤ v i) →
      let r := Stopped.indexed A k w v
      ∃ t : ℕ, (t : ℝ) ≤ T * ((A.card : ℝ)+1)^2 ∧
        (∀ j ≥ t, M.output (M.step^[j] (Store.start L)) = some r) ∧
        (∀ i, ((M.step^[i] (Store.start L)).width : ℝ) ≤ W * ((A.card : ℝ)+1)) ∧
        r.2 = inputScore A k w v r.1 ∧ ∀ x, inputScore A k w v x ≤ r.2 := by
  obtain ⟨p,C,h⟩ := hq.complete
  let K := multiplier (frontFactor+C)
  refine ⟨machine program.param.ρ (splitCode (layout program.param.ρ) p),
    K*timeConstant,K*spaceConstant,?_⟩
  intro α A k w v L hl hr hn
  exact padded_indexed p C h A k w v hl hr hn

end
end Lumii.PlaneCut.Ram.Dfs
