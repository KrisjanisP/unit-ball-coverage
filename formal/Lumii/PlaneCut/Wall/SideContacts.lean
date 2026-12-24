import Lumii.PlaneCut.Run

/-! At most two candidate points per circle and parent graph. The mark
filter later discards roots on the wrong side or off the circle. -/

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical
open Lumii.SphereChart Lumii.PlanarCandidates

def sidePoints (k : Key) : Side → Finset Plane
  | .flat y => {point (k.1 0 + Real.sqrt (k.2 - (y-k.1 1)^2)) y,
      point (k.1 0 - Real.sqrt (k.2 - (y-k.1 1)^2)) y}
  | .arc l _ => pairPoints k l

theorem sidePoints_card (k : Key) (s : Side) : (sidePoints k s).card ≤ 2 := by
  cases s with
  | flat y =>
    exact (Finset.card_insert_le _ _).trans (by simp)
  | arc l u => exact card_pairPoints_le k l

theorem arc_injective {k : Key} {u v : Bool} {x : ℝ}
    (hr : 0 < k.2 - (x - k.1 0)^2)
    (he : (Side.arc k u).height x = (Side.arc k v).height x) : u = v := by
  have hp := Real.sqrt_pos.2 hr
  cases u <;> cases v <;> simp [Side.height, arcPath, point] at he ⊢ <;> linarith

theorem sidePoints_mem (k : Key) (u : Bool) (x : ℝ) (s : Side)
    (hr : 0 < k.2 - (x - k.1 0)^2)
    (hn : Side.arc k u ≠ s)
    (hs : ∀ l v, s = Side.arc l v → 0 ≤ l.2 - (x - l.1 0)^2)
    (he : (Side.arc k u).height x = s.height x) :
    arcPath k u x ∈ sidePoints k s := by
  have hk := arcPath_on k u x hr.le
  cases s with
  | flat y =>
    have hy : arcPath k u x 1 = y := by simpa [Side.height] using he
    have hx : arcPath k u x 0 = x := by simp [arcPath, point]
    rw [norm_sq_plane] at hk
    simp only [PiLp.sub_apply, hx, hy] at hk
    have hd : 0 ≤ k.2 - (y - k.1 1)^2 := by nlinarith [sq_nonneg (x - k.1 0)]
    have hsq := Real.sq_sqrt hd
    have hx' : x = k.1 0 + Real.sqrt (k.2 - (y-k.1 1)^2) ∨
        x = k.1 0 - Real.sqrt (k.2 - (y-k.1 1)^2) := by
      have hsq' : (x - k.1 0)^2 = (Real.sqrt (k.2 - (y-k.1 1)^2))^2 := by
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h | h <;> [left; right] <;> linarith
    have hpoint : arcPath k u x = point x y := by
      ext i
      fin_cases i <;> simp [point, hx, hy]
    simp only [sidePoints, Finset.mem_insert, Finset.mem_singleton]
    rcases hx' with h | h
    · left; rw [hpoint, h]
    · right; rw [hpoint, h]
  | arc l v =>
    by_cases hkl : k = l
    · subst l
      exact False.elim (hn (by rw [arc_injective hr he]))
    · apply mem_pairPoints_of_on hkl hk
      have hp : arcPath k u x = arcPath l v x := by
        ext i
        fin_cases i
        · simp [arcPath, point]
        · exact he
      rw [hp]
      exact arcPath_on l v x (hs l v rfl)

end
end Lumii.PlaneCut.Wall
