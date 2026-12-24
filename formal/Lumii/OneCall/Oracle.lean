import Lumii.OneCall.Spacing
import Lumii.MachineCircles

/-!
Use the sorted coordinate gaps in the one-call reduction. The construction
accepts any planar optimum with its score, in particular the pair returned
by the fixed circle machine on the transformed rows.
-/

open Lumii.SphereChart Lumii.CapTransfer

namespace Lumii.OneCall
noncomputable section

variable {I : Type} [Fintype I] (a : I → Space) (b w : I → ℝ)

def radius := sortedRadius (tipPoints (rotated a b) b)

theorem single_query (hw : ∀ i, 0 ≤ w i) :
    let A := rotated a b
    let r := radius a b
    Fintype.card (Index A b) ≤ 2 * Fintype.card I + 1 ∧ valid A b w r ∧
      ∀ p : Plane × ℝ, correct A b w r p →
        let z := recover a b w r p
        ‖z.1‖ = 1 ∧ z.2 = capWeight a b w z.1 ∧
          ∀ x, ‖x‖ = 1 → capWeight a b w x ≤ z.2 :=
  cap_transfer a b w _ hw (sorted_spacing _ _)

def answer :=
  let A := rotated a b
  let r := radius a b
  recover a b w r (MachineCircles.answer (center A b r) (square A b r)
    (inside A b w r) (extWeight A b w r))

theorem answer_spec (hw : ∀ i, 0 ≤ w i) :
    let z := answer a b w
    ‖z.1‖ = 1 ∧ z.2 = capWeight a b w z.1 ∧
      ∀ x, ‖x‖ = 1 → capWeight a b w x ≤ z.2 := by
  obtain ⟨_,⟨hq,hw'⟩,hp⟩ := single_query a b w hw
  exact hp _ (MachineCircles.answer_spec _ _ _ _ hq hw')

end
end Lumii.OneCall
