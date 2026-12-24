import Lumii.Driver.VoteClouds

/-! Every off-diagonal displacement is separated from all other pairs,
including the diagonal pairs whose displacements are the original votes. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus

theorem distinct_shift {n : ℕ} (v : Fin n → Space) (i j k l : Fin n)
    (hij : i ≠ j) (hne : (i,j) ≠ (k,l)) :
    2 < dist (target v j - source v i) (target v l - source v k) := by
  have hM : 1 ≤ magnitude v := by
    unfold magnitude above
    exact le_add_of_nonneg_right (Finset.le_max' _ _ (by simp))
  have hL : 256 * magnitude v ≤ spacing v :=
    le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by simp))
  have hpos : 0 ≤ spacing v := by linarith
  have gap (a b : ℤ) (hab : a ≠ b) :
      spacing v ≤ |spacing v * ((a : ℝ) - (b : ℝ))| := by
    rw [abs_mul, abs_of_nonneg hpos, ← Int.cast_sub, ← Int.cast_abs]
    apply le_mul_of_one_le_right hpos
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hab)
  have sep : ∃ c : Fin 3, spacing v ≤
      |(source v j c - source v i c) - (source v l c - source v k c)| := by
    by_cases hd : (j.val : ℤ) - i.val = (l.val : ℤ) - k.val
    · have he : (j.val : ℤ)^2 - (i.val : ℤ)^2 ≠ (l.val : ℤ)^2 - (k.val : ℤ)^2 := by
        intro heq
        rw [sq_sub_sq, sq_sub_sq, ← hd] at heq
        have hd0 : (j.val : ℤ) - i.val ≠ 0 := by omega
        have hs := mul_right_cancel₀ hd0 heq
        exact hne (Prod.ext (show i = k by omega) (show j = l by omega))
      refine ⟨1, ?_⟩
      change spacing v ≤ |(spacing v * (j.val : ℝ)^2 - spacing v * (i.val : ℝ)^2) -
        (spacing v * (l.val : ℝ)^2 - spacing v * (k.val : ℝ)^2)|
      simp only [← mul_sub]
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast] using gap _ _ he
    · refine ⟨0, ?_⟩
      change spacing v ≤ |(spacing v * (j.val : ℝ) - spacing v * (i.val : ℝ)) -
        (spacing v * (l.val : ℝ) - spacing v * (k.val : ℝ))|
      simp only [← mul_sub]
      simpa only [Int.cast_sub, Int.cast_natCast] using gap _ _ hd
  obtain ⟨c, hc⟩ := sep
  by_contra! hclose
  rw [dist_eq_norm] at hclose
  have hcoord := (PiLp.norm_apply_le _ c).trans hclose
  rw [Real.norm_eq_abs] at hcoord
  change |(source v j c + v j c - source v i c) -
    (source v l c + v l c - source v k c)| ≤ 2 at hcoord
  have hj := abs_le.mp (vote_bound v j c)
  have hl := abs_le.mp (vote_bound v l c)
  have hub : |(source v j c - source v i c) - (source v l c - source v k c)| ≤
      2 + 2 * magnitude v :=
    abs_le.mpr ⟨by linarith only [(abs_le.mp hcoord).1, hj.2, hl.1],
      by linarith only [(abs_le.mp hcoord).2, hj.1, hl.2]⟩
  linarith only [hc, hub, hL, hM]

theorem cloud_spacing {n : ℕ} (v : Fin n → Space) :
    (∀ i j, i ≠ j → 2 < dist (source v i) (source v j)) ∧
    (∀ i j, i ≠ j → 2 < dist (target v i) (target v j)) := by
  constructor
  · intro i j hij
    simpa only [dist_sub_left] using
      distinct_shift v i j j j hij (fun h => hij (congrArg Prod.fst h))
  · intro i j hij
    simpa only [dist_sub_right] using
      distinct_shift v j i j j hij.symm (fun h => hij (congrArg Prod.snd h))

end Lumii.Driver.Consensus
