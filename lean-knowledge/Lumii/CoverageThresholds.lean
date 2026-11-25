import Lumii.CompactExpansion

/-!
Coverage is indexed, so equal constraints still contribute separately.
These statements preserve every attainable coverage threshold, including
the empty domain and zero threshold. They do not compute a safe shift.
-/

namespace Lumii

noncomputable def depth {X ι : Type*} [Fintype ι]
    (f : ι → X → ℝ) (b : ι → ℝ) (x : X) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => b i ≤ f i x).card

theorem coverage_threshold_iff {X ι : Type*} [Fintype ι]
    (K : Set X) (f : ι → X → ℝ) (b : ι → ℝ) (k : ℕ) :
    (∃ x ∈ K, k ≤ depth f b x) ↔
      ∃ s : Finset ι, k ≤ s.card ∧ Feasible K f b s := by
  classical
  constructor
  · rintro ⟨x, hx, hk⟩
    refine ⟨Finset.univ.filter (fun i => b i ≤ f i x), hk, x, hx, ?_⟩
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  · rintro ⟨s, hk, x, hx, hs⟩
    refine ⟨x, hx, hk.trans ?_⟩
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs i hi⟩

theorem thresholds_preserved_of_subsets_preserved {X ι : Type*} [Fintype ι]
    (K : Set X) (f : ι → X → ℝ) (b c : ι → ℝ)
    (h : ∀ s : Finset ι, Feasible K f b s ↔ Feasible K f c s) (k : ℕ) :
    (∃ x ∈ K, k ≤ depth f b x) ↔ (∃ x ∈ K, k ≤ depth f c x) := by
  rw [coverage_threshold_iff, coverage_threshold_iff]
  constructor
  · rintro ⟨s, hk, hs⟩
    exact ⟨s, hk, (h s).mp hs⟩
  · rintro ⟨s, hk, hs⟩
    exact ⟨s, hk, (h s).mpr hs⟩

theorem compact_expansion_preserves_coverage_thresholds {X ι : Type*}
    [TopologicalSpace X] [Fintype ι]
    (K : Set X) (hK : IsCompact K) (f : ι → X → ℝ)
    (hf : ∀ i, ContinuousOn (f i) K) (b : ι → ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ι → ℝ,
      (∀ i, 0 ≤ δ i ∧ δ i < η) → ∀ k : ℕ,
      ((∃ x ∈ K, k ≤ depth f b x) ↔
        ∃ x ∈ K, k ≤ depth f (fun i => b i - δ i) x) := by
  obtain ⟨η, hη, hall⟩ := compact_expansion_preserves_all_subsets K hK f hf b
  exact ⟨η, hη, fun δ hδ k =>
    thresholds_preserved_of_subsets_preserved K f b (fun i => b i - δ i) (hall δ hδ) k⟩

end Lumii
