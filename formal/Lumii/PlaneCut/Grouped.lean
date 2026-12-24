import Lumii.PlaneCut.Visit

/-! Group an indexed family with arbitrary repetitions before the cutting search. -/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut
noncomputable section

def groupedWeight {α : Type*} (L : Finset α) (key : α → Key) (w : α → ℝ)
    (k : Key) : ℝ := by
  classical
  exact ∑ a ∈ L.filter (fun a => key a = k), w a

def inputScore {α : Type*} (L : Finset α) (key : α → Key)
    (inside outside : α → ℝ) (x : Plane) : ℝ :=
  ∑ a ∈ L, ((if ‖x - (key a).1‖^2 ≤ (key a).2 then inside a else 0) +
    (if (key a).2 ≤ ‖x - (key a).1‖^2 then outside a else 0))

theorem grouped_realScore_eq {α : Type*} (L : Finset α) (key : α → Key)
    (inside outside : α → ℝ) (x : Plane) :
    realScore (L.image key) (groupedWeight L key inside) (groupedWeight L key outside) x =
      inputScore L key inside outside x := by
  classical
  unfold realScore inputScore
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := L) (t := L.image key) (g := key) (fun a ha => Finset.mem_image_of_mem key ha)]
  apply Finset.sum_congr rfl
  intro k hk
  unfold groupedWeight
  rw [Finset.sum_add_distrib]
  congr 1
  all_goals
    by_cases h : ‖x - k.1‖ ^ 2 ≤ k.2 <;>
    by_cases h' : k.2 ≤ ‖x - k.1‖ ^ 2 <;>
    simp only [h, h', ↓reduceIte] <;>
    first
    | (apply Finset.sum_congr rfl
       intro a ha
       have he := (Finset.mem_filter.mp ha).2
       simp [he, h, h'])
    | (symm
       apply Finset.sum_eq_zero
       intro a ha
       have he := (Finset.mem_filter.mp ha).2
       simp [he, h, h'])

theorem grouped_planeDepth_spec {α ι : Type*} (L : Finset α) (key : α → Key)
    (inside outside : α → ℝ) (P : Plan ι) (n : ℕ) (root : ι) (corner : Plane)
    (hp : ∀ a ∈ L, 0 < (key a).2)
    (hn : ∀ a ∈ L, 0 ≤ inside a ∧ 0 ≤ outside a)
    (h : Ready P n root) (hc : corner ∉ P.cell root)
    (hencl : ∀ a ∈ L, ∀ x : Plane, ‖x - (key a).1‖ ^ 2 ≤ (key a).2 →
      x ∈ P.cell root) :
    let r := planeDepth P n root corner (L.image key)
      (groupedWeight L key inside) (groupedWeight L key outside)
    r.2 = inputScore L key inside outside r.1 ∧
      ∀ x, inputScore L key inside outside x ≤ r.2 := by
  classical
  have hp' : ∀ k ∈ L.image key, 0 < k.2 := by
    rintro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact hp a ha
  have hn' : ∀ k ∈ L.image key,
      0 ≤ groupedWeight L key inside k ∧ 0 ≤ groupedWeight L key outside k := by
    intro k hk
    constructor <;> unfold groupedWeight <;> apply Finset.sum_nonneg <;>
      intro a ha
    · exact (hn a (Finset.mem_filter.mp ha).1).1
    · exact (hn a (Finset.mem_filter.mp ha).1).2
  have he' : ∀ k ∈ L.image key, ∀ x : Plane, ‖x - k.1‖ ^ 2 ≤ k.2 →
      x ∈ P.cell root := by
    rintro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact hencl a ha
  have hs := planeDepth_spec P n root corner (L.image key)
    (groupedWeight L key inside) (groupedWeight L key outside) hp' hn' h hc he'
  simpa only [grouped_realScore_eq] using hs

end
end Lumii.PlaneCut
