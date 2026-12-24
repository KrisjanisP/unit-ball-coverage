import Lumii.ScoreBound.Grid

/-!
Each grid node realizes exactly its two chosen tails on every axis.
-/

namespace Lumii.ScoreBound

variable {D m : ℕ}

theorem axial (hD : 0 < D) (hm : 0 < m) (x : Point D) (i : Label D m)
    (h : dist x (site i) ≤ 1) :
    |(radius D m • x : Point D) i.1 - mark D i.2.1 i.2.2| ≤ radius D m := by
  have ht := (site_test hD hm x i).mp h
  simpa [PiLp.sub_apply, raw, Real.norm_eq_abs] using
    (PiLp.norm_apply_le (radius D m • x - raw i) i.1).trans ht

theorem witness (hD : 0 < D) (hm : 0 < m) (h : Choice D m) (i : Label D m) :
    dist (centre h) (site i) ≤ 1 ↔ chosen h i := by
  have hr := radius_pos hD hm
  have hscale : radius D m • centre h = node h := smul_inv_smul₀ hr.ne' _
  rcases i with ⟨a, k, s⟩
  constructor
  · intro hx
    have ha := axial hD hm (centre h) (a, k, s) hx
    rw [hscale, node, WithLp.ofLp_toLp, abs_le] at ha
    cases s <;>
      simp only [chosen, mark, Bool.false_eq_true, ite_false, ite_true, Fin.le_def] at ha ⊢
    · by_contra! hlt
      have hgap : (k.val : ℝ) + 1 ≤ (h a).val := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · by_contra! hlt
      have hgap : ((h a).val : ℝ) + 1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
  · intro hc
    have hlarge := radius_large hD hm
    have bound (l : Fin m) : 0 ≤ (l.val : ℝ) ∧ (l.val : ℝ) < m :=
      ⟨by positivity, by exact_mod_cast l.isLt⟩
    have ha : |node h a - mark D k s| ≤ radius D m - 1 := by
      have hk := bound k
      have hh := bound (h a)
      rw [node, WithLp.ofLp_toLp, abs_le]
      cases s <;>
        simp only [chosen, mark, Bool.false_eq_true, ite_false, ite_true, Fin.le_def] at hc ⊢
      · have hle : ((h a).val : ℝ) ≤ k.val := by exact_mod_cast hc
        constructor <;> linarith
      · have hle : (k.val : ℝ) ≤ (h a).val := by exact_mod_cast hc
        constructor <;> linarith
    rw [site_test hD hm, hscale, ← sq_le_sq₀ (norm_nonneg _) hr.le,
      EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ j : Fin D, ((4 * (m : ℝ)) ^ 2 + if j = a then (radius D m - 1) ^ 2 else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j = a
        · subst j
          simp only [PiLp.sub_apply, raw, ite_true]
          exact (sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2).trans
            (le_add_of_nonneg_left (sq_nonneg _))
        · simp only [PiLp.sub_apply, raw, ite_eq_right hj, sub_zero, add_zero, node]
          have hh := bound (h j)
          apply sq_le_sq' <;> linarith
      _ = radius D m / 2 + (radius D m - 1) ^ 2 := by
        simp [Finset.sum_add_distrib, radius]
        ring
      _ ≤ radius D m ^ 2 := by nlinarith [(Nat.cast_nonneg (α := ℝ) m)]

end Lumii.ScoreBound
