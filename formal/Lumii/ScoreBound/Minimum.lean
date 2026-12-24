import Lumii.ScoreBound.Sharp

/-! The grid attains the lower bound with ordinary subset sums. -/

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

variable {D m : ℕ}

theorem minimum_forms (hD : 0 < D) (hm : 0 < m) :
    ∃ F : Finset (Score (Label D m)),
      F.card = m^D ∧
      (∀ f ∈ F, ∃ c : Choice D m, f = prize (pattern c)) ∧
      (∀ f ∈ F, Preserves f) ∧
      Exact (captured site) F ∧
      ∀ w : Label D m → ℝ, (∀ i, 0 ≤ w i) →
        ∃ x : Point D,
          (∀ y, prize (captured site y) w ≤ prize (captured site x) w) ∧
          (∀ f ∈ F, f w ≤ prize (captured site x) w) ∧
          ∃ f ∈ F, f w = prize (captured site x) w := by
  let F : Finset (Score (Label D m)) :=
    Finset.univ.image (fun c : Choice D m => prize (pattern c))
  have hpres : ∀ f ∈ F, Preserves f := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨c, _, rfl⟩
    intro a b c' d h
    simp only [prize, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => congrFun h i
  have hnonneg :
      ∀ w : Label D m → ℝ, (∀ i, 0 ≤ w i) →
        ∃ x : Point D,
          (∀ y, prize (captured site y) w ≤ prize (captured site x) w) ∧
          (∀ f ∈ F, f w ≤ prize (captured site x) w) ∧
          ∃ f ∈ F, f w = prize (captured site x) w := by
    intro w hw
    have hne : (Finset.univ : Finset (Choice D m)).Nonempty :=
      ⟨fun _ => ⟨0, hm⟩, Finset.mem_univ _⟩
    obtain ⟨c, _, hc⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Choice D m))
        (fun c => prize (pattern c) w) hne
    refine ⟨centre c, ?_, ?_, ?_⟩
    · intro y
      obtain ⟨c', hsub⟩ := extends_grid hD hm y
      rw [at_centre hD hm c]
      calc
        prize (captured site y) w ≤ prize (pattern c') w :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hw i
        _ ≤ prize (pattern c) w := hc c' (Finset.mem_univ c')
    · intro f hf
      rcases Finset.mem_image.mp hf with ⟨c', _, rfl⟩
      rw [at_centre hD hm c]
      exact hc c' (Finset.mem_univ c')
    · refine ⟨prize (pattern c),
        Finset.mem_image_of_mem (fun c : Choice D m => prize (pattern c)) (Finset.mem_univ c),
        ?_⟩
      rw [at_centre hD hm c]
  have hexact : Exact (captured site) F := by
    intro w hw
    refine hnonneg w fun i => ?_
    rcases hw i with hi | hi <;> rw [hi] <;> norm_num
  have hcard_ge : m ^ D ≤ F.card :=
    two_weight_bound hD hm F hpres hexact
  have hcard_le : F.card ≤ m ^ D := by
    calc
      F.card ≤ (Finset.univ : Finset (Choice D m)).card := Finset.card_image_le
      _ = Fintype.card (Choice D m) := Finset.card_univ
      _ = m ^ D := choice_card D m
  refine ⟨F, le_antisymm hcard_le hcard_ge, ?_, hpres, hexact, hnonneg⟩
  intro f hf
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hf
  exact ⟨c,hc.symm⟩

end
end Lumii.ScoreBound
