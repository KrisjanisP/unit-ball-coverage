import Lumii.PlanarCandidates

/-! Conflict lists, offset propagation, and the finite candidates local to a leaf. -/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut
noncomputable section

/-- Only points of the region itself count, not points of its closure. -/
def conflicts (F : Finset (Plane × ℝ)) (T : Set Plane) : Finset (Plane × ℝ) := by
  classical
  exact F.filter (fun k => ∃ x ∈ T, ‖x - k.1‖ ^ 2 = k.2)

theorem conflicts_subset {F : Finset (Plane × ℝ)} {T : Set Plane} :
    conflicts F T ⊆ F := by
  classical
  exact Finset.filter_subset _ _

theorem conflicts_nested {F : Finset (Plane × ℝ)} {T U : Set Plane} (h : U ⊆ T) :
    conflicts (conflicts F T) U = conflicts F U := by
  classical
  ext k
  simp only [conflicts, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hk, _⟩, hu⟩
    exact ⟨hk, hu⟩
  · rintro ⟨hk, ⟨x, hx, he⟩⟩
    exact ⟨⟨hk, ⟨x, h hx, he⟩⟩, ⟨x, hx, he⟩⟩

def contrib (inside outside : Plane × ℝ → ℝ) (k : Plane × ℝ) (x : Plane) : ℝ :=
  (if ‖x - k.1‖ ^ 2 ≤ k.2 then inside k else 0) +
    (if k.2 ≤ ‖x - k.1‖ ^ 2 then outside k else 0)

theorem contrib_eq {T : Set Plane} {z x : Plane} {k : Plane × ℝ}
    (inside outside : Plane × ℝ → ℝ) (hT : IsPreconnected T) (hz : z ∈ T) (hx : x ∈ T)
    (h : ∀ y ∈ T, ‖y - k.1‖ ^ 2 ≠ k.2) :
    contrib inside outside k z = contrib inside outside k x := by
  have hc : ContinuousOn (fun y : Plane => ‖y - k.1‖ ^ 2) T :=
    ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
  have hz' := h z hz
  by_cases hzlt : ‖z - k.1‖ ^ 2 < k.2
  · have hxlt : ‖x - k.1‖ ^ 2 < k.2 := by
      by_contra hn
      have he := hT.intermediate_value₂ hz hx hc continuousOn_const (le_of_lt hzlt) (le_of_not_gt hn)
      obtain ⟨y, hy, he⟩ := he
      exact h y hy he
    simp [contrib, le_of_lt hzlt, le_of_lt hxlt, not_le_of_gt hzlt, not_le_of_gt hxlt]
  · have hzgt : k.2 < ‖z - k.1‖ ^ 2 := lt_of_le_of_ne (le_of_not_gt hzlt) (Ne.symm hz')
    have hxgt : k.2 < ‖x - k.1‖ ^ 2 := by
      by_contra hn
      have he := hT.intermediate_value₂ hx hz hc continuousOn_const (le_of_not_gt hn) (le_of_lt hzgt)
      obtain ⟨y, hy, he⟩ := he
      exact h y hy he
    simp [contrib, le_of_lt hzgt, le_of_lt hxgt, not_le_of_gt hzgt, not_le_of_gt hxgt]

theorem child_score {F : Finset (Plane × ℝ)} {T : Set Plane} {z x : Plane}
    (inside outside : Plane × ℝ → ℝ) (hT : IsPreconnected T) (hz : z ∈ T) (hx : x ∈ T) :
    realScore F inside outside x = realScore (F \ conflicts F T) inside outside z +
      realScore (conflicts F T) inside outside x := by
  classical
  change (∑ k ∈ F, contrib inside outside k x) =
    (∑ k ∈ F \ conflicts F T, contrib inside outside k z) +
      (∑ k ∈ conflicts F T, contrib inside outside k x)
  rw [← Finset.sum_sdiff (conflicts_subset (F := F) (T := T))]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  apply (contrib_eq inside outside hT hz hx ?_).symm
  intro y hy he
  have hnot := (Finset.mem_sdiff.mp hk).2
  exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hk).1, ⟨y, hy, he⟩⟩)

theorem leaf_witness_iff {F : Finset (Plane × ℝ)} {T : Set Plane} {x : Plane}
    (hp : ∀ k ∈ F, 0 < k.2) (hx : x ∈ T) :
    x ∈ witnesses (conflicts F T) ↔ x ∈ witnesses F := by
  classical
  simp only [witnesses, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_biUnion]
  constructor
  · rintro (h | ⟨k, hk, he⟩ | ⟨k, hk, l, hl, he⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨k, conflicts_subset hk, he⟩)
    · exact Or.inr (Or.inr ⟨k, conflicts_subset hk, l, conflicts_subset hl, he⟩)
  · rintro (h | ⟨k, hk, he⟩ | ⟨k, hk, l, hl, he⟩)
    · exact Or.inl h
    · apply Or.inr; apply Or.inl
      refine ⟨k, ?_, he⟩
      exact Finset.mem_filter.mpr ⟨hk, ⟨x, hx, by rw [← he]; exact rightMark_on k (hp k hk)⟩⟩
    · apply Or.inr; apply Or.inr
      obtain ⟨h₁, h₂⟩ := on_of_mem_pairPoints he
      refine ⟨k, Finset.mem_filter.mpr ⟨hk, ⟨x, hx, h₁⟩⟩,
        l, Finset.mem_filter.mpr ⟨hl, ⟨x, hx, h₂⟩⟩, he⟩

theorem score_off {F : Finset (Plane × ℝ)} {x : Plane}
    (inside outside : Plane × ℝ → ℝ) (h : ∀ k ∈ F, k.2 < ‖x - k.1‖ ^ 2) :
    realScore F inside outside x = ∑ k ∈ F, outside k := by
  classical
  unfold realScore
  apply Finset.sum_congr rfl
  intro k hk
  simp [not_le_of_gt (h k hk), le_of_lt (h k hk)]

end
end Lumii.PlaneCut
