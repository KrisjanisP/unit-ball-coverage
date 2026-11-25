import Lumii.SpatialCoverage

/-!
Compress equal supports into two multiplicities, one on each closed side.
On the circle itself both multiplicities contribute.
-/

open Lumii.SphereChart

namespace Lumii.SpatialCoverage

variable {ι : Type*}

structure GroupedCircles where
  supports : Finset (Plane × ℝ)
  positive : ∀ k ∈ supports, 0 < k.2
  insideWeight : Plane × ℝ → ℕ
  outsideWeight : Plane × ℝ → ℕ

noncomputable def GroupedCircles.score (G : GroupedCircles) (x : Plane) : ℕ := by
  classical
  exact ∑ k ∈ G.supports,
    ((if ‖x - k.1‖ ^ 2 ≤ k.2 then G.insideWeight k else 0) +
    (if k.2 ≤ ‖x - k.1‖ ^ 2 then G.outsideWeight k else 0))

noncomputable def group (F : CircleFamily ι) : GroupedCircles := by
  classical
  let key := fun i => (F.center i, F.radiiSq i)
  refine ⟨F.active.image key, ?_,
    fun k => ((F.active.filter fun i => key i = k).filter fun i => F.inside i = true).card,
    fun k => ((F.active.filter fun i => key i = k).filter fun i => F.inside i = false).card⟩
  intro k hk
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
  exact F.positive i hi

theorem grouped_score_eq (F : CircleFamily ι) (x : Plane) :
    (group F).score x = (F.labels x).card := by
  classical
  let key := fun i => (F.center i, F.radiiSq i)
  have hmaps : ∀ i ∈ F.labels x, key i ∈ F.active.image key := by
    intro i hi
    exact Finset.mem_image_of_mem key (Finset.mem_filter.mp hi).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  simp only [GroupedCircles.score, group]
  apply Finset.sum_congr rfl
  intro k hk
  let s := F.active.filter fun i => key i = k
  have hf : (F.labels x).filter (fun i => key i = k) =
      s.filter (fun i => if F.inside i then ‖x - k.1‖ ^ 2 ≤ k.2
        else k.2 ≤ ‖x - k.1‖ ^ 2) := by
    ext i
    simp only [CircleFamily.labels, Finset.mem_filter, s]
    constructor
    · rintro ⟨⟨hi, hc⟩, he⟩
      have hc' : F.center i = k.1 ∧ F.radiiSq i = k.2 := by
        simpa [key, Prod.ext_iff] using he
      exact ⟨⟨hi, he⟩, by simpa [hc'.1, hc'.2] using hc⟩
    · rintro ⟨⟨hi, he⟩, hc⟩
      have hc' : F.center i = k.1 ∧ F.radiiSq i = k.2 := by
        simpa [key, Prod.ext_iff] using he
      exact ⟨⟨hi, by simpa [hc'.1, hc'.2] using hc⟩, he⟩
  rw [hf]
  change (if ‖x - k.1‖ ^ 2 ≤ k.2 then (s.filter fun i => F.inside i = true).card else 0) +
    (if k.2 ≤ ‖x - k.1‖ ^ 2 then (s.filter fun i => F.inside i = false).card else 0) = _
  by_cases h₁ : ‖x - k.1‖ ^ 2 ≤ k.2 <;>
    by_cases h₂ : k.2 ≤ ‖x - k.1‖ ^ 2
  · simp only [h₁, h₂, ↓reduceIte]
    simpa using (Finset.card_filter_add_card_filter_not (s := s) (fun i => F.inside i = true))
  · simp [h₁, h₂]
  · simp [h₁, h₂]
  · exact (h₁ (le_of_not_ge h₂)).elim

def ExactOnGroups (solve : GroupedCircles → Plane) : Prop :=
  ∀ G : GroupedCircles, G.supports.Nonempty → ∀ x, G.score x ≤ G.score (solve G)

/-- Even on arbitrary natural weights the grouped contract has a mathematical
witness, independently of any spatial solver. -/
theorem exists_exact_on_groups : ∃ solve : GroupedCircles → Plane, ExactOnGroups solve := by
  classical
  have attains (G : GroupedCircles) : ∃ x, ∀ y, G.score y ≤ G.score x := by
    apply exists_score_max _ (∑ k ∈ G.supports, (G.insideWeight k + G.outsideWeight k))
    intro x
    apply Finset.sum_le_sum
    intro k _
    apply Nat.add_le_add <;> split <;> simp
  exact ⟨fun G => (attains G).choose, fun G _ => (attains G).choose_spec⟩

theorem grouped_solver_exact (solve : GroupedCircles → Plane) (hs : ExactOnGroups solve) :
    ExactOnCircles (fun F : CircleFamily ι => solve (group F)) := by
  intro F hF x
  have hg : (group F).supports.Nonempty := by
    classical
    obtain ⟨i, hi⟩ := hF
    exact ⟨(F.center i, F.radiiSq i), Finset.mem_image_of_mem _ hi⟩
  simpa only [grouped_score_eq] using hs (group F) hg x

theorem place_grouped_spec [Fintype ι] (solve : GroupedCircles → Plane) (hs : ExactOnGroups solve)
    (p : ι → Space) :
    let r := place (fun F => solve (group F)) p
    r.count = r.indices.card ∧ (∀ j, j ∈ r.indices ↔ dist r.center (p j) ≤ 1) ∧
      ∀ y : Space, (Finset.univ.filter fun j => dist y (p j) ≤ 1).card ≤ r.count :=
  place_spec (grouped_solver_exact solve hs) p

end Lumii.SpatialCoverage
