import Lumii.ScoreBound.Approximation

/-!
Decompose a sum of demands into binary frequency layers. Choosing a most
frequent index on each axis gives a single pattern optimal on every layer.
-/

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

variable {D m : ℕ}

private theorem symmetric_axis (w : Label D m → ℝ) (j : Fin D) (b : Fin m)
    (hw : ∀ k, w (j, k, false) = w (j, k, true)) :
    axisScore w j b = (∑ k, w (j, k, true)) + w (j, b, true) := by
  have hterm (k : Fin m) :
      (if k ≤ b then w (j, k, true) else 0) + (if b ≤ k then w (j, k, false) else 0) =
        w (j, k, true) + (if k = b then w (j, k, true) else 0) := by
    rcases lt_trichotomy k b with h | rfl | h
    · simp [h.le, h.ne, not_le.mpr h]
    · simp [hw]
    · simp [h.le, h.ne', not_le.mpr h, hw]
  rw [axisScore, Fintype.sum_congr _ _ hterm, Finset.sum_add_distrib,
    Fintype.sum_ite_eq' b (fun k => w (j, k, true))]

theorem demand_prize (b c : Choice D m) :
    prize (pattern c) (demand b) = (D : ℝ) + agreements b c := by
  rw [prize_pattern]
  calc
    _ = ∑ j : Fin D, (1 + if b j = c j then 1 else 0 : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [symmetric_axis _ _ _ (fun _ => rfl)]
      simp [demand, eq_comm (a := c j)]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_boole]; simp [agreements]

private def frequency (A : Finset (Choice D m)) (j : Fin D) (k : Fin m) : ℕ :=
  (A.filter fun b => k = b j).card

private def layer (A : Finset (Choice D m)) (t : ℕ) (i : Label D m) : ℝ :=
  if t < frequency A i.1 i.2.1 then 1 else 0

private theorem demand_sum (A : Finset (Choice D m)) :
    ∑ b ∈ A, demand b = ∑ t ∈ Finset.range A.card, layer A t := by
  funext i
  have hle : frequency A i.1 i.2.1 ≤ A.card := Finset.card_filter_le _ _
  have hfilter : ((Finset.range A.card).filter fun t => t < frequency A i.1 i.2.1) =
      Finset.range (frequency A i.1 i.2.1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_iff_right_of_imp fun h => lt_of_lt_of_le h hle
  simp only [Finset.sum_apply, demand, layer, Finset.sum_boole, hfilter, Finset.card_range]
  rfl

/-- Retaining zero layers makes the two sums have the same number of terms,
so the constant part of a score contributes equally to both. -/
private theorem score_layers (A : Finset (Choice D m)) (f : Score (Label D m))
    (hf : Preserves f) :
    ∑ b ∈ A, f (demand b) = ∑ t ∈ Finset.range A.card, f (layer A t) := by
  let g : (Label D m → ℝ) →+ ℝ :=
    { toFun := fun w => f w - f 0
      map_zero' := sub_self _
      map_add' := by
        intro x y
        linarith [hf x y (x + y) 0 (add_zero _).symm] }
  have he := congrArg g (demand_sum A)
  rw [map_sum, map_sum] at he
  change ∑ b ∈ A, (f (demand b) - f 0) =
    ∑ t ∈ Finset.range A.card, (f (layer A t) - f 0) at he
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, sub_left_inj] using he

theorem layer_bound (hD : 0 < D) (hm : 0 < m) (A : Finset (Choice D m))
    (f : Score (Label D m)) (hf : Preserves f)
    (hu : ∀ w, bits w → ∃ x : Point D, f w ≤ prize (captured site x) w) :
    ∃ c : Choice D m, (∑ b ∈ A, f (demand b)) ≤ ∑ b ∈ A, ((D : ℝ) + agreements b c) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hex (j : Fin D) : ∃ k, ∀ l, frequency A j l ≤ frequency A j k := by
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (frequency A j) hne
    exact ⟨k, fun l => hk l (Finset.mem_univ l)⟩
  choose c hc using hex
  have hbest (t : ℕ) : f (layer A t) ≤ prize (pattern c) (layer A t) := by
    have hw : bits (layer A t) := by
      intro i
      unfold layer
      split <;> simp
    obtain ⟨x, hx⟩ := hu _ hw
    obtain ⟨d, hd⟩ := prize_le_pattern hD hm (bits_nonneg hw) x
    refine (hx.trans hd).trans ?_
    rw [prize_pattern, prize_pattern]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [symmetric_axis _ _ _ (fun _ => rfl), symmetric_axis _ _ _ (fun _ => rfl)]
    refine add_le_add_right ?_ _
    by_cases h : t < frequency A j (d j)
    · simp [layer, h, lt_of_lt_of_le h (hc j (d j))]
    · simpa [layer, h] using bits_nonneg hw (j, c j, true)
  have hp : Preserves (prize (pattern c)) := by
    intro a b d e h
    simp only [prize, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => congrFun h i
  refine ⟨c, ?_⟩
  rw [score_layers A f hf, show (∑ b ∈ A, ((D : ℝ) + agreements b c)) =
    ∑ b ∈ A, prize (pattern c) (demand b) by simp only [demand_prize],
    score_layers A _ hp]
  exact Finset.sum_le_sum fun t _ => hbest t

end
end Lumii.ScoreBound
