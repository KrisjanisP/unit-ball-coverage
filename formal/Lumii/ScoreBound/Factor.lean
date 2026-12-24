import Lumii.ScoreBound.Sharp

/-!
On the lower-bound grid, each pattern's prize is a sum of independent axis
scores. Adjacent steps exchange two labels, so a scan can optimize each axis
before adding the winning scores. `Formula` counts the gates of a fixed expression.
-/

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

variable {D m : ℕ}

def axisScore (w : Label D m → ℝ) (j : Fin D) (b : Fin m) : ℝ :=
  ∑ k : Fin m, ((if k ≤ b then w (j, k, true) else 0) +
    (if b ≤ k then w (j, k, false) else 0))

theorem axis_step (w : Label D m → ℝ) (j : Fin D) (b c : Fin m) (h : c.val = b.val + 1) :
    axisScore w j c = axisScore w j b + w (j, c, true) - w (j, b, false) := by
  have hterm (k : Fin m) :
      (if k ≤ c then w (j, k, true) else 0) + (if c ≤ k then w (j, k, false) else 0) =
        ((if k ≤ b then w (j, k, true) else 0) + (if b ≤ k then w (j, k, false) else 0)) +
        (if k = c then w (j, c, true) else 0) - (if k = b then w (j, b, false) else 0) := by
    have ht : (if k ≤ c then w (j, k, true) else 0) =
        (if k ≤ b then w (j, k, true) else 0) + (if k = c then w (j, c, true) else 0) := by
      rcases eq_or_ne k c with rfl | hkc
      · have hnb : ¬ k ≤ b := by rw [Fin.le_def]; omega
        simp [hnb]
      · have hne : k.val ≠ c.val := fun heq => hkc (Fin.ext heq)
        by_cases hkb : k ≤ b
        · have hkc' : k ≤ c := by rw [Fin.le_def] at hkb ⊢; omega
          simp [hkb, hkc', hkc]
        · have hkc' : ¬ k ≤ c := by rw [Fin.le_def] at hkb ⊢; omega
          simp [hkb, hkc', hkc]
    have hf : (if c ≤ k then w (j, k, false) else 0) =
        (if b ≤ k then w (j, k, false) else 0) - (if k = b then w (j, b, false) else 0) := by
      rcases eq_or_ne k b with rfl | hkb
      · have hnc : ¬ c ≤ k := by rw [Fin.le_def]; omega
        simp [hnc]
      · have hne : k.val ≠ b.val := fun heq => hkb (Fin.ext heq)
        by_cases hbk : b ≤ k
        · have hck : c ≤ k := by rw [Fin.le_def] at hbk ⊢; omega
          simp [hbk, hck, hkb]
        · have hck : ¬ c ≤ k := by rw [Fin.le_def] at hbk ⊢; omega
          simp [hbk, hck, hkb]
    rw [ht, hf]
    ring
  unfold axisScore
  rw [Fintype.sum_congr _ _ hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq_of_mem' Finset.univ c (fun _ => w (j, c, true)) (Finset.mem_univ c),
    Finset.sum_ite_eq_of_mem' Finset.univ b (fun _ => w (j, b, false)) (Finset.mem_univ b)]

theorem prize_pattern (w : Label D m → ℝ) (c : Choice D m) :
    prize (pattern c) w = ∑ j, axisScore w j (c j) := by
  rw [prize, pattern, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, chosen, axisScore, Bool.false_eq_true, ↓reduceIte]

theorem factor (hD : 0 < D) (hm : 0 < m) (w : Label D m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : Choice D m) (hbest : ∀ j k, axisScore w j k ≤ axisScore w j (h j)) :
    prize (captured site (centre h)) w = (∑ j, axisScore w j (h j)) ∧
      ∀ x : Point D, prize (captured site x) w ≤ prize (captured site (centre h)) w := by
  have hcent : prize (captured site (centre h)) w = ∑ j, axisScore w j (h j) := by
    rw [at_centre hD hm h, prize_pattern]
  refine ⟨hcent, fun x => ?_⟩
  obtain ⟨c, hc⟩ := extends_grid hD hm x
  calc
    prize (captured site x) w ≤ prize (pattern c) w :=
      Finset.sum_le_sum_of_subset_of_nonneg hc (fun i _ _ => hw i)
    _ = ∑ j, axisScore w j (c j) := prize_pattern w c
    _ ≤ ∑ j, axisScore w j (h j) := Finset.sum_le_sum fun j _ => hbest j (c j)
    _ = prize (captured site (centre h)) w := hcent.symm

theorem exists_best (hm : 0 < m) (w : Label D m → ℝ) :
    ∃ h : Choice D m, ∀ j k, axisScore w j k ≤ axisScore w j (h j) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hex (j : Fin D) : ∃ b : Fin m, ∀ k : Fin m, axisScore w j k ≤ axisScore w j b := by
    obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ (axisScore w j) hne
    exact ⟨b, fun k => hb k (Finset.mem_univ k)⟩
  exact ⟨fun j => Classical.choose (hex j), fun j => Classical.choose_spec (hex j)⟩

end
end Lumii.ScoreBound
