import Mathlib

/-!
Compact-domain threshold expansion.

The four exported theorems passed the Lean build and dependency audit on 2026-11-08.
Run check.py for a current receipt bound to this source's hashes.
The intended model is a finite indexed family, so repeated constraints
retain their separate labels. Compactness is an explicit hypothesis.
-/

namespace Lumii

def Feasible {X ι : Type*} (K : Set X) (f : ι → X → ℝ)
    (b : ι → ℝ) (s : Finset ι) : Prop :=
  ∃ x ∈ K, ∀ i ∈ s, b i ≤ f i x

theorem feasible_becomes_strict {X ι : Type*} {K : Set X}
    {f : ι → X → ℝ} {b : ι → ℝ} {s : Finset ι}
    (h : Feasible K f b s) (δ : ι → ℝ) (hδ : ∀ i ∈ s, 0 < δ i) :
    ∃ x ∈ K, ∀ i ∈ s, b i - δ i < f i x := by
  rcases h with ⟨x, hx, hcover⟩
  refine ⟨x, hx, ?_⟩
  intro i hi
  have hc := hcover i hi
  have hd := hδ i hi
  linarith

private theorem finite_uniform_radius {J : Type*} [Fintype J]
    (P : J → ℝ → Prop)
    (hmono : ∀ j {r t : ℝ}, t ≤ r → P j r → P j t)
    (hex : ∀ j, ∃ r : ℝ, 0 < r ∧ P j r) :
    ∃ r : ℝ, 0 < r ∧ ∀ j, P j r := by
  classical
  have hfinite : ∀ s : Finset J, ∃ r : ℝ, 0 < r ∧ ∀ j ∈ s, P j r := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨1, by norm_num, ?_⟩
        simp
    | @insert a s ha ih =>
        obtain ⟨r, hr, hpr⟩ := hex a
        obtain ⟨t, ht, hpt⟩ := ih
        refine ⟨min r t, lt_min hr ht, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with hja | hjs
        · subst j
          exact hmono a (min_le_left r t) hpr
        · exact hmono j (min_le_right r t) (hpt j hjs)
  obtain ⟨r, hr, hp⟩ := hfinite Finset.univ
  exact ⟨r, hr, fun j => hp j (Finset.mem_univ j)⟩

theorem fixed_subset_expansion {X ι : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (f : ι → X → ℝ)
    (hf : ∀ i, ContinuousOn (f i) K) (b : ι → ℝ) (s : Finset ι) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ι → ℝ,
      (∀ i, 0 ≤ δ i ∧ δ i < η) →
      (Feasible K f b s ↔ Feasible K f (fun i => b i - δ i) s) := by
  classical
  by_cases hs : s.Nonempty
  · by_cases hfeasible : Feasible K f b s
    · refine ⟨1, by norm_num, ?_⟩
      intro δ hδ
      constructor
      · intro _
        rcases hfeasible with ⟨x, hx, hcover⟩
        refine ⟨x, hx, ?_⟩
        intro i hi
        have hc := hcover i hi
        have hd := (hδ i).1
        linarith
      · intro _
        exact hfeasible
    · let gap : X → ℝ := fun x => s.sup' hs (fun i => b i - f i x)
      have hcontinuous : ContinuousOn gap K := by
        apply ContinuousOn.finset_sup'_apply hs
        intro i hi
        exact (continuousOn_const : ContinuousOn (fun _ : X => b i) K).sub (hf i)
      have hpositive : ∀ x ∈ K, 0 < gap x := by
        intro x hx
        by_contra hnot
        have hgap : gap x ≤ 0 := le_of_not_gt hnot
        apply hfeasible
        refine ⟨x, hx, ?_⟩
        intro i hi
        have hle : b i - f i x ≤ gap x :=
          Finset.le_sup' (fun j => b j - f j x) hi
        linarith
      obtain ⟨η, hη, hbound⟩ := hK.exists_forall_le' hcontinuous hpositive
      refine ⟨η, hη, ?_⟩
      intro δ hδ
      constructor
      · intro h
        exact False.elim (hfeasible h)
      · rintro ⟨x, hx, hcover⟩
        have hbelow : gap x < η := by
          apply (Finset.sup'_lt_iff hs).2
          intro i hi
          have hc := hcover i hi
          have hd := (hδ i).2
          linarith
        exact False.elim ((not_lt_of_ge (hbound x hx)) hbelow)
  · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    refine ⟨1, by norm_num, ?_⟩
    intro δ hδ
    simp [Feasible, hempty]

theorem compact_expansion_preserves_all_subsets {X ι : Type*}
    [TopologicalSpace X] [Fintype ι]
    (K : Set X) (hK : IsCompact K) (f : ι → X → ℝ)
    (hf : ∀ i, ContinuousOn (f i) K) (b : ι → ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ι → ℝ,
      (∀ i, 0 ≤ δ i ∧ δ i < η) → ∀ s : Finset ι,
      (Feasible K f b s ↔ Feasible K f (fun i => b i - δ i) s) := by
  classical
  let P : Finset ι → ℝ → Prop := fun s η => ∀ δ : ι → ℝ,
    (∀ i, 0 ≤ δ i ∧ δ i < η) →
    (Feasible K f b s ↔ Feasible K f (fun i => b i - δ i) s)
  have hmono : ∀ s {r t : ℝ}, t ≤ r → P s r → P s t := by
    intro s r t htr hp δ hδ
    apply hp δ
    intro i
    exact ⟨(hδ i).1, lt_of_lt_of_le (hδ i).2 htr⟩
  have hex : ∀ s : Finset ι, ∃ η : ℝ, 0 < η ∧ P s η := by
    intro s
    exact fixed_subset_expansion K hK f hf b s
  obtain ⟨η, hη, hall⟩ := finite_uniform_radius P hmono hex
  exact ⟨η, hη, fun δ hδ s => hall s δ hδ⟩

theorem certificate_from_preserved_feasibility {X ι : Type*}
    {K : Set X} {f : ι → X → ℝ} {b : ι → ℝ}
    {δ : ι → ℝ} {s : Finset ι}
    (hpreserve : Feasible K f b s ↔ Feasible K f (fun i => b i - δ i) s)
    {x : X} (hx : x ∈ K) (hcover : ∀ i ∈ s, b i - δ i ≤ f i x) :
    Feasible K f b s := by
  exact hpreserve.mpr ⟨x, hx, hcover⟩

end Lumii
