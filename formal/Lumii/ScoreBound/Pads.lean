import Lumii.ScoreBound.Sharp

/-! Extra rational sites along a diagonal, isolated from the grid and from each other. -/

namespace Lumii.ScoreBound
noncomputable section

variable {D m r : ℕ}

def pad (D : ℕ) (k : Fin r) : Point D := WithLp.toLp 2 fun _ => 10 + 4*(k.val:ℝ)

def padded (i : Label D m ⊕ Fin r) : Point D := Sum.elim site (pad D) i

private theorem coord_le_dist (x y : Point D) (j : Fin D) :
    |x j - y j| ≤ dist x y := by
  rw [dist_eq_norm]
  have h := PiLp.norm_apply_le (x - y) j
  rwa [PiLp.sub_apply, Real.norm_eq_abs] at h

theorem pad_far (hD : 0 < D) (hm : 0 < m) (i : Label D m) (k : Fin r) :
    2 < dist (site i) (pad D k) := by
  have hr : 0 < radius D m := radius_pos hD hm
  have hlarge := radius_large hD hm
  have hi : (i.2.1.val : ℝ) < m := Nat.cast_lt.mpr i.2.1.isLt
  have hmark : mark D i.2.1 i.2.2 ≤ radius D m * 2 := by
    unfold mark
    split_ifs <;> linarith
  have hscale : radius D m • site i = raw i := smul_inv_smul₀ hr.ne' _
  have hmul : radius D m * site i i.1 = mark D i.2.1 i.2.2 := by
    have h := congrArg (fun x : Point D => x i.1) hscale
    rw [PiLp.smul_apply, smul_eq_mul] at h
    change _ = if i.1 = i.1 then mark D i.2.1 i.2.2 else 0 at h
    exact h.trans (ite_eq_left rfl)
  have hsite : site i i.1 ≤ 2 := (mul_le_mul_iff_right₀ hr).mp (hmul.trans_le hmark)
  have hle := coord_le_dist (site i) (pad D k) i.1
  have hpad : pad D k i.1 = 10 + 4 * (k.val : ℝ) := rfl
  have hk : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  linarith [neg_le_abs (site i i.1 - pad D k i.1)]

theorem pads_far (hD : 0 < D) (k l : Fin r) (hne : k ≠ l) :
    2 < dist (pad D k) (pad D l) := by
  let j : Fin D := ⟨0, hD⟩
  have hle := coord_le_dist (pad D k) (pad D l) j
  have hk : pad D k j = 10 + 4 * (k.val : ℝ) := rfl
  have hl : pad D l j = 10 + 4 * (l.val : ℝ) := rfl
  rcases lt_or_gt_of_ne (mt Fin.ext hne) with h | h
  · have hgap : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [neg_le_abs (pad D k j - pad D l j)]
  · have hgap : (l.val : ℝ) + 1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt h
    linarith [le_abs_self (pad D k j - pad D l j)]

theorem padded_injective (hD : 0 < D) (hm : 0 < m) :
    Function.Injective (padded (D:=D) (m:=m) (r:=r)) := by
  rintro (i | k) (j | l) h
  · exact congrArg Sum.inl (site_injective hD hm h)
  · have hfar := pad_far hD hm i l
    change site i = pad D l at h
    rw [h, dist_self] at hfar
    linarith
  · have hfar := pad_far hD hm j k
    change pad D k = site j at h
    rw [← h, dist_self] at hfar
    linarith
  · refine congrArg Sum.inr ?_
    by_contra hne
    have hfar := pads_far hD k l hne
    change pad D k = pad D l at h
    rw [h, dist_self] at hfar
    linarith

theorem padded_rational (i : Label D m ⊕ Fin r) (j : Fin D) :
    ∃ q : ℚ, padded i j = (q:ℝ) := by
  rcases i with i | k
  · exact site_rational i j
  · refine ⟨10 + 4 * (k.val : ℚ), ?_⟩
    change 10 + 4 * (k.val : ℝ) = _
    push_cast
    rfl

end
end Lumii.ScoreBound
