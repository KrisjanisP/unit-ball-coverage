import Lumii.Driver.Matches
import Lumii.Driver.DetError

/-! A scale chosen once from the votes protects both the first-coordinate
gaps and every nonzero volume on the moment curve. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus

variable {n : ℕ} (v : Fin n → Space)

private lemma two_magnitude_lt_spacing : 2 * magnitude v < spacing v := by
  have hM := magnitude_pos v
  have h256 : 256 * magnitude v ≤ spacing v :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))
  linarith

private lemma spacing_pos : 0 < spacing v := by
  linarith only [magnitude_pos v, two_magnitude_lt_spacing v]

private lemma target_apply (i : Fin n) (j : Fin 3) :
    target v i j = source v i j + v i j := rfl

private lemma first_coord_sep {i j : Fin n} (hij : i ≠ j) :
    spacing v ≤ |source v i 0 - source v j 0| := by
  change spacing v ≤ |spacing v * (i.val : ℝ) - spacing v * (j.val : ℝ)|
  rw [← mul_sub, abs_mul, abs_of_pos (spacing_pos v)]
  exact le_mul_of_one_le_right (spacing_pos v).le (index_sep hij)

private lemma source_injective : Function.Injective (source v) := by
  intro i j h
  by_contra hij
  have hgap := first_coord_sep v hij
  rw [h, sub_self, abs_zero] at hgap
  exact (spacing_pos v).not_ge hgap

private lemma target_injective : Function.Injective (target v) := by
  intro i j h
  by_contra hij
  have h0 : target v i 0 = target v j 0 := congrArg (fun x : Space => x 0) h
  rw [target_apply, target_apply] at h0
  have hi := abs_le.mp (vote_bound v i 0)
  have hj := abs_le.mp (vote_bound v j 0)
  have hub : |source v i 0 - source v j 0| ≤ 2 * magnitude v :=
    abs_le.mpr ⟨by linarith only [h0, hi.2, hj.1], by linarith only [h0, hi.1, hj.2]⟩
  exact (two_magnitude_lt_spacing v).not_ge ((first_coord_sep v hij).trans hub)

private lemma source_rat (hr : ∀ i j, ∃ t : ℚ, v i j = (t : ℝ)) (i : Fin n) (j : Fin 3) :
    ∃ t : ℚ, source v i j = (t : ℝ) := by
  obtain ⟨q, hq⟩ := spacing_rat v hr
  fin_cases j
  · exact ⟨q * (i.val : ℚ), by simp [source, curve, moment, hq]⟩
  · exact ⟨q * (i.val : ℚ) ^ 2, by simp [source, curve, moment, hq]⟩
  · exact ⟨q * (i.val : ℚ) ^ 3, by simp [source, curve, moment, hq]⟩

private lemma target_rat (hr : ∀ i j, ∃ t : ℚ, v i j = (t : ℝ)) (i : Fin n) (j : Fin 3) :
    ∃ t : ℚ, target v i j = (t : ℝ) := by
  obtain ⟨s, hs⟩ := source_rat v hr i j
  obtain ⟨t, ht⟩ := hr i j
  exact ⟨s + t, by rw [target_apply, hs, ht, Rat.cast_add]⟩

private lemma source_det_ne_zero (i : Fin 4 → Fin n) (hi : Function.Injective i) :
    (differences (source v) i).det ≠ 0 :=
  abs_pos.mp ((pow_pos (spacing_pos v) 3).trans_le (curve_volume (spacing_pos v).le i hi))

private lemma target_det_ne_zero (i : Fin 4 → Fin n) (hi : Function.Injective i) :
    (differences (target v) i).det ≠ 0 := by
  let M := magnitude v
  let L := spacing v
  let A := L * ((n : ℝ) + 1) ^ 3
  have hM : 0 < M := magnitude_pos v
  have hL : 0 < L := spacing_pos v
  have hLA : L ≤ A := le_mul_of_one_le_right hL.le (one_le_pow₀ (by simp))
  have hMA : 2 * M ≤ A := (two_magnitude_lt_spacing v).le.trans hLA
  have h144 : 144 * M * ((n : ℝ) + 1) ^ 6 < L := by
    change _ < 256 * M * ((n : ℝ) + 1) ^ 6
    gcongr
    norm_num
  have hpert : 144 * M * A ^ 2 < L ^ 3 := by
    calc
      144 * M * A ^ 2 = (144 * M * ((n : ℝ) + 1) ^ 6) * L ^ 2 := by dsimp [A]; ring
      _ < L * L ^ 2 := mul_lt_mul_of_pos_right h144 (pow_pos hL 2)
      _ = L ^ 3 := by ring
  let X := differences (source v) i
  let Y := differences (target v) i
  have hx : ∀ r c, |X r c| ≤ A := fun r c => curve_bound hL.le i r c
  have he : ∀ r c, |Y r c - X r c| ≤ 2 * M := by
    intro r c
    have hdiff : Y r c - X r c = v (i r.succ) c - v (i 0) c := by
      simp only [Y, X, differences, Matrix.of_apply, target_apply]
      ring
    rw [hdiff, two_mul]
    exact (abs_sub _ _).trans (add_le_add (vote_bound v _ _) (vote_bound v _ _))
  have herr := det_error hM.le hMA X Y hx he
  have hvol : L ^ 3 ≤ |X.det| := curve_volume hL.le i hi
  intro hY
  change Y.det = 0 at hY
  rw [hY, zero_sub, abs_neg] at herr
  exact hpert.not_ge (hvol.trans herr)

theorem vote_clouds (hr : ∀ i j, ∃ t : ℚ, v i j = (t : ℝ)) :
    Cloud (source v) ∧ Cloud (target v) :=
  ⟨⟨source_injective v, source_rat v hr, source_det_ne_zero v⟩,
   ⟨target_injective v, target_rat v hr, target_det_ne_zero v⟩⟩

end Lumii.Driver.Consensus
