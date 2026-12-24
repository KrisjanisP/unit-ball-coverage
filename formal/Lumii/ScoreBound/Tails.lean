import Lumii.ScoreBound.Grid

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

variable {D m : ℕ}

def pattern (h : Choice D m) : Finset (Label D m) :=
  Finset.univ.filter (chosen h)

theorem pattern_size (h : Choice D m) : (pattern h).card = D * (m + 1) := by
  have hterm (j : Fin D) (k : Fin m) :
      (if chosen h (j, k, true) then 1 else 0) + (if chosen h (j, k, false) then 1 else 0) =
        1 + if k = h j then 1 else 0 := by
    rcases lt_trichotomy k (h j) with hlt | heq | hgt
    · simp [chosen, le_of_lt hlt, not_le_of_gt hlt, ne_of_lt hlt]
    · simp [chosen, heq]
    · simp [chosen, le_of_lt hgt, not_le_of_gt hgt, (ne_of_lt hgt).symm]
  have haxis (j : Fin D) :
      ∑ k : Fin m, (1 + if k = h j then 1 else 0) = m + 1 := by
    rw [Finset.sum_add_distrib]
    simp
  rw [pattern, Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, hterm, haxis]
  simp

theorem pattern_injective : Function.Injective (pattern (D := D) (m := m)) := by
  intro h g hfg
  funext j
  have htrue : (j, h j, true) ∈ pattern h := by simp [pattern, chosen]
  have hfalse : (j, h j, false) ∈ pattern h := by simp [pattern, chosen]
  rw [hfg] at htrue hfalse
  have hle : h j ≤ g j := by simpa [pattern, chosen] using htrue
  have hge : g j ≤ h j := by simpa [pattern, chosen] using hfalse
  exact le_antisymm hle hge

theorem extends_pattern (hm : 0 < m) (S : Finset (Label D m))
    (h : ∀ j k l, (j, k, true) ∈ S → (j, l, false) ∈ S → k ≤ l) :
    ∃ c : Choice D m, S ⊆ pattern c := by
  cases m with
  | zero => omega
  | succ n =>
    let T (j : Fin D) : Finset (Fin (n + 1)) :=
      insert 0 (Finset.univ.filter fun k => (j, k, true) ∈ S)
    let c : Choice D (n + 1) := fun j => (T j).max' (Finset.insert_nonempty _ _)
    have hsub : S ⊆ pattern c := by
      intro ⟨j, k, b⟩ hmem
      cases b with
      | true =>
        have hk : k ∈ T j := by simp [T, hmem]
        have hle : k ≤ c j := Finset.le_max' (T j) k hk
        simpa [pattern, chosen] using hle
      | false =>
        have hle : c j ≤ k :=
          Finset.max'_le (T j) _ k fun a ha => by
            simp only [T, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ha
            rcases ha with rfl | hatrue
            · exact Fin.zero_le k
            · exact h j a k hatrue hmem
        simpa [pattern, chosen] using hle
    exact ⟨c,hsub⟩

end
end Lumii.ScoreBound
