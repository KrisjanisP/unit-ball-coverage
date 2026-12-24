import Lumii.OneCall.Separated
import Lumii.OneCall.Enclose

/-! Combine two separated scores without an extra disk bonus. -/

open Lumii.SphereChart

namespace Lumii.Tangent
noncomputable section

def copies (R V : Plane → ℝ) (v x : Plane) := R x + V (x - v)

theorem copies_spec (R V g : Plane → ℝ) (E G d : ℝ) (v : Plane)
    (hd : 0 < d) (hv : 2 * d < ‖v‖)
    (hfar : ∀ x, d ≤ ‖x‖ → R x = E ∧ V x = E + G)
    (hg : ∀ x, 0 ≤ g x) (ht : ∀ x, V x ≤ R x + G + g x)
    (heat : ∀ x, g x ≠ 0 → ‖x‖ < d ∧ V x = R x + G + g x)
    (p : Plane) (hp : ∀ y, copies R V v y ≤ copies R V v p) :
    let z := OneCall.decode d v p
    copies R V v p = E + G + (R z + g z) ∧ ∀ x, R x + g x ≤ R z + g z := by
  have hjoin (x : Plane) :
      OneCall.joined R (fun y => V y - G) 0 d v x = copies R V v x - G := by
    simp only [OneCall.joined, ite_self, add_zero, copies]
    ring
  have hfar' (x : Plane) (hx : d ≤ ‖x‖) : R x = E ∧ V x - G = E :=
    ⟨(hfar x hx).1, by linarith only [(hfar x hx).2]⟩
  have ht' (x : Plane) : V x - G ≤ 0 + R x + g x := by
    linarith only [ht x]
  have heat' (x : Plane) (hx : g x ≠ 0) : ‖x‖ < d ∧ V x - G = 0 + R x + g x :=
    ⟨(heat x hx).1, by linarith only [(heat x hx).2]⟩
  have hp' (y : Plane) :
      OneCall.joined R (fun x => V x - G) 0 d v y ≤
        OneCall.joined R (fun x => V x - G) 0 d v p := by
    rw [hjoin, hjoin]
    exact sub_le_sub_right (hp y) G
  obtain ⟨hvalue, hopt⟩ :=
    OneCall.separated R (fun x => V x - G) g E 0 d v hd hv hfar' hg ht' heat' p hp'
  rw [hjoin] at hvalue
  exact ⟨by linarith only [hvalue], hopt⟩

end
end Lumii.Tangent
