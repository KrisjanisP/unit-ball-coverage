import Lumii.ScoreBound.Approximation

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

variable {D m r : ℕ}

/-- Every chosen axis of a maximizing subset beats every unchosen one. -/
private theorem heavy_axes (hr : r ≤ D) (A : Fin D → ℝ) :
    ∃ s ∈ (Finset.univ : Finset (Fin D)).powersetCard r,
      (r : ℝ) * (∑ j, A j) ≤ (D : ℝ) * ∑ j ∈ s, A j := by
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Fin D)).powersetCard r) (fun t => ∑ j ∈ t, A j)
    (Finset.powersetCard_nonempty.mpr (by simpa using hr))
  refine ⟨s, hs, ?_⟩
  have hcard := (Finset.mem_powersetCard.mp hs).2
  have hswap (j : Fin D) (hj : j ∈ sᶜ) (i : Fin D) (hi : i ∈ s) : A j ≤ A i := by
    have hnew : j ∉ s.erase i := fun h => Finset.mem_compl.mp hj (Finset.mem_of_mem_erase h)
    have h := hmax (insert j (s.erase i)) (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem hnew, Finset.card_erase_of_mem hi,
          Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩), hcard]⟩)
    rw [Finset.sum_insert hnew, ← Finset.add_sum_erase s A hi] at h
    exact le_of_add_le_add_right h
  have cross : (∑ j ∈ sᶜ, ∑ _i ∈ s, A j) ≤ ∑ _j ∈ sᶜ, ∑ i ∈ s, A i :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum (hswap j hj)
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at cross
  have hD : (D : ℝ) = (s.card : ℝ) + (sᶜ.card : ℝ) := by
    exact_mod_cast (show D = s.card + sᶜ.card by simp)
  rw [← Finset.sum_add_sum_compl s A, ← hcard, hD, mul_add, add_mul]
  exact add_le_add le_rfl cross

theorem axis_endpoints {w : Label D m → ℝ} (hw : ∀ i, 0 ≤ w i)
    (lo hi : Fin m) (hlo : ∀ k, lo ≤ k) (hhi : ∀ k, k ≤ hi) (j : Fin D) (b : Fin m) :
    axisScore w j b ≤ axisScore w j lo + axisScore w j hi := by
  unfold axisScore
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [ite_eq_left (hlo k), ite_eq_left (hhi k)]
  calc
    _ ≤ w (j, k, true) + w (j, k, false) :=
      add_le_add (by split <;> first | exact le_rfl | exact hw _)
        (by split <;> first | exact le_rfl | exact hw _)
    _ ≤ _ := by
      rw [add_comm (w (j, k, true)) (w (j, k, false))]
      exact add_le_add (le_add_of_nonneg_left (ite_nonneg (hw _) le_rfl))
        (le_add_of_nonneg_right (ite_nonneg (hw _) le_rfl))

private def fillAxes (s : Finset (Fin D)) (a : s → Fin m) (k : Fin m) : Choice D m :=
  fun j => if hj : j ∈ s then a ⟨j, hj⟩ else k

theorem approximation_upper {D m r : ℕ} (hD : 0 < D) (hm : 0 < m) (hr : r ≤ D) :
    ∃ F : Finset (Score (Label D m)), F.card ≤ D.choose r * m^r ∧
      (∀ f ∈ F, ∃ b c : Choice D m, f = fun w => (prize (pattern b) w + prize (pattern c) w)/2) ∧
      Achieves (fun w => ∀ i, 0 ≤ w i) (((D:ℝ) + r)/(2*D)) F := by
  let lo : Fin m := ⟨0, hm⟩
  let hi : Fin m := ⟨m - 1, by omega⟩
  let score (s : Finset (Fin D)) (a : s → Fin m) : Score (Label D m) := fun w =>
    (prize (pattern (fillAxes s a lo)) w + prize (pattern (fillAxes s a hi)) w) / 2
  let axes := (Finset.univ : Finset (Fin D)).powersetCard r
  let F := axes.biUnion fun s => Finset.univ.image (score s)
  have form (f : Score (Label D m)) (hf : f ∈ F) :
      ∃ b c : Choice D m, f = fun w => (prize (pattern b) w + prize (pattern c) w)/2 := by
    obtain ⟨s, _, hfs⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hfs
    exact ⟨fillAxes s a lo, fillAxes s a hi, rfl⟩
  refine ⟨F, ?_, form, ?_⟩
  · calc
      F.card ≤ ∑ s ∈ axes, (Finset.univ.image (score s)).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ axes, m ^ r := by
        refine Finset.sum_le_sum fun s hs => Finset.card_image_le.trans ?_
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
          (Finset.mem_powersetCard.mp hs).2]
      _ = _ := by simp [axes, Finset.card_powersetCard]
  intro w hw
  constructor
  · intro f hf
    obtain ⟨b, c, rfl⟩ := form f hf
    rcases le_total (prize (pattern b) w) (prize (pattern c) w) with h | h
    · refine ⟨centre c, ?_⟩
      rw [at_centre hD hm]
      linarith
    · refine ⟨centre b, ?_⟩
      rw [at_centre hD hm]
      linarith
  intro x
  obtain ⟨b, hb⟩ := prize_le_pattern hD hm hw x
  let A (j : Fin D) := axisScore w j (b j)
  obtain ⟨s, hs, hsum⟩ := heavy_axes hr A
  let a : s → Fin m := fun j => b j.val
  refine ⟨score s a, Finset.mem_biUnion.mpr
    ⟨s, hs, Finset.mem_image_of_mem (score s) (Finset.mem_univ a)⟩, ?_⟩
  have hpair : (∑ j, A j) + (∑ j ∈ s, A j) ≤
      prize (pattern (fillAxes s a lo)) w + prize (pattern (fillAxes s a hi)) w := by
    have hsel : (∑ j ∈ s, A j) = ∑ j, if j ∈ s then A j else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsel, prize_pattern, prize_pattern, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ s
    · simp [fillAxes, hj, a, A]
    · simp only [fillAxes, hj, ↓reduceDIte, ↓reduceIte, add_zero]
      exact axis_endpoints hw lo hi (fun k => Nat.zero_le k.val)
        (fun k => by rw [Fin.le_def]; dsimp [hi]; omega) j (b j)
  refine (mul_le_mul_of_nonneg_left hb (by positivity :
    0 ≤ ((D : ℝ) + r) / (2 * D))).trans ?_
  unfold score
  rw [prize_pattern, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  dsimp only [A] at hsum hpair
  linarith only [hsum, mul_le_mul_of_nonneg_left hpair (Nat.cast_nonneg (α := ℝ) D)]

end
end Lumii.ScoreBound
