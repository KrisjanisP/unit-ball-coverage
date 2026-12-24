import Lumii.CapTransfer

/-! Combine two scores on separated copies of the plane. -/

open Lumii.SphereChart

namespace Lumii.OneCall
noncomputable section

def joined (R T : Plane → ℝ) (K d : ℝ) (v x : Plane) :=
  R x + (if ‖x‖ ≤ d then K else 0) + T (x - v)

def decode (d : ℝ) (v x : Plane) :=
  if ‖x‖ ≤ d then x else x - v

/-- Every maximizer of the separated score decodes to a maximizer of `R + g`,
with the same additive offset even on the boundary of the closed disk. -/
theorem separated (R T g : Plane → ℝ) (E K d : ℝ) (v : Plane)
    (hd : 0 < d) (hv : 2 * d < ‖v‖)
    (hfar : ∀ x, d ≤ ‖x‖ → R x = E ∧ T x = E)
    (hg : ∀ x, 0 ≤ g x) (ht : ∀ x, T x ≤ K + R x + g x)
    (heat : ∀ x, g x ≠ 0 → ‖x‖ < d ∧ T x = K + R x + g x)
    (p : Plane) (hp : ∀ y, joined R T K d v y ≤ joined R T K d v p) :
    let z := decode d v p
    joined R T K d v p = K + E + (R z + g z) ∧ ∀ x, R x + g x ≤ R z + g z := by
  have hsep (x : Plane) (hx : ‖x‖ ≤ d) : d < ‖x - v‖ := by
    rw [norm_sub_rev]
    linarith only [hv, hx, norm_sub_norm_le v x]
  have inside (x : Plane) (hx : ‖x‖ ≤ d) : joined R T K d v x = K + E + R x := by
    rw [joined, ite_eq_left hx, (hfar _ (hsep x hx).le).2]
    ring
  have lower (x : Plane) : K + E + (R x + g x) ≤ joined R T K d v p := by
    by_cases h : g x = 0
    · rw [h, add_zero]
      by_cases hx : ‖x‖ ≤ d
      · rw [← inside x hx]
        exact hp x
      -- A boundary point gets the disk bonus and still has the far-field score.
      let y : Plane := WithLp.toLp 2 ![d, 0]
      have hy : ‖y‖ = d := by
        rw [← Real.sqrt_sq (norm_nonneg y), norm_sq_plane]
        simp [y, Real.sqrt_sq hd.le]
      have hxy : R x = R y := (hfar x (lt_of_not_ge hx).le).1.trans (hfar y hy.ge).1.symm
      rw [hxy, ← inside y hy.le]
      exact hp y
    · obtain ⟨hx, hT⟩ := heat x h
      have hout : d < ‖x + v‖ := by
        by_contra! hin
        have hdist := hsep (x + v) hin
        rw [add_sub_cancel_right] at hdist
        exact hx.not_ge hdist.le
      refine le_trans ?_ (hp (x + v))
      rw [joined, ite_eq_right hout.not_ge, (hfar _ hout.le).1, add_sub_cancel_right, hT]
      exact le_of_eq (by ring)
  let z := decode d v p
  have upper : joined R T K d v p ≤ K + E + (R z + g z) := by
    by_cases h : ‖p‖ ≤ d
    · rw [inside p h, show z = p from ite_eq_left h]
      exact add_le_add_right (le_add_of_nonneg_right (hg p)) _
    · rw [joined, ite_eq_right h, (hfar p (lt_of_not_ge h).le).1,
        show z = p - v from ite_eq_right h]
      linarith only [ht (p - v)]
  exact ⟨le_antisymm upper (lower z), fun x => le_of_add_le_add_left ((lower x).trans upper)⟩

end
end Lumii.OneCall
