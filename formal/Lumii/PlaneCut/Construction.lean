import Lumii.PlaneCut.Reduce.Assembly
import Lumii.PlaneCut.Trace.CellMasks
import Lumii.PlaneCut.Trace.PairMasks
import Lumii.PlaneCut.Trace.Masks
import Lumii.PlaneCut.Reduce.Tune

/-!
The local sample theorem supplies the geometric masks, compression,
selection rule and numerical parameters. The assembled traversal still
needs a valid drawing. This is a specification with mathematical reals.
-/

open Lumii.SphereChart

namespace Lumii.PlaneCut
noncomputable section
open scoped Classical

namespace Trace

def catalogue : Reduce.Catalogue Key := cellMasks.join pairMasks

theorem geometric : Reduce.Geometric catalogue :=
  ⟨fun c => Or.inl ⟨c, rfl⟩, fun c q => Or.inr ⟨(c,q), rfl⟩⟩

theorem masks_spec (L : List Key) :
    (catalogue.masks L).card ≤ catalogue.A * (1 + L.length)^catalogue.h ∧
    (∀ c : Trapezoid, ∃ E ∈ catalogue.masks L, ∀ k ∈ L, k ∈ E ↔ c.reaches k) ∧
    (∀ (c : Trapezoid) (q : Key), ∃ E ∈ catalogue.masks L,
      ∀ k ∈ L, k ∈ E ↔ finiteMeet c.band.region q k) := by
  refine ⟨catalogue.size L, fun c => ?_, fun c q => ?_⟩
  · obtain ⟨E, h, hh⟩ := catalogue.covers L _ (geometric.child c)
    exact ⟨E, h, fun k hk => (hh k hk).symm⟩
  · obtain ⟨E, h, hh⟩ := catalogue.covers L _ (geometric.pair c q)
    exact ⟨E, h, fun k hk => (hh k hk).symm⟩

end Trace

namespace Construction

open Trace Reduce

def settings : Parameters catalogue := catalogue.tune
def ratio : ℕ := settings.ρ
def draws : ℕ := 4 * ratio * settings.j
def capacity : ℕ := 2 ^ catalogue.rootExp ratio

theorem constants :
    2 ≤ ratio ∧ 0 < settings.j ∧ capacity ≤ catalogue.scale * ratio^4 ∧
    32 * (1 + (draws : ℝ) + (draws : ℝ)^2 / (4 * (ratio : ℝ))) ≤ (ratio : ℝ)^2/2 :=
  ⟨settings.ratio, settings.power,
    (catalogue.capacity_spec ratio 0 (lt_of_lt_of_le (by decide : 0 < 2) settings.ratio)).2.1,
    settings.coefficient⟩

theorem summary (c : Trapezoid) {F : Finset Key} (hp : Positive F) (hf : F.Nonempty) :
    (settings.sketch F).pool.card ≤ capacity ∧
      Approximates (settings.sketch F) F c.band.region
        (fun U => U ∈ Set.range (fun u : Trapezoid => u.band.region))
        ratio settings.j (weight (pad F)) :=
  settings.summary geometric c hp hf

def sample (c : Trapezoid) (F : Finset Key) : Finset Key :=
  c.choose (settings.sketch F) ratio settings.j

theorem sample_spec (c : Trapezoid) {F : Finset Key} (hp : Positive F) (hf : F.Nonempty) :
    let H := sample c F
    H ⊆ F ∧ H.card ≤ draws ∧
      unorderedPairCount H c.band.region ≤ 4 * (draws : ℝ)^2 *
        (4 * unorderedPairCount F c.band.region / (F.card : ℝ)^2 + 1 / (16 * (ratio : ℝ))) ∧
      ∀ u : Trapezoid, u.band.region ⊆ c.band.region →
        Disjoint (conflicts F u.band.region) H →
        ((conflicts F u.band.region).card : ℝ) < (F.card : ℝ) / ratio := by
  have h := Sketch.choose_spec (summary c hp hf).2 settings.ratio settings.power
  have he : sample c F = (settings.sketch F).choose c.band.region ratio settings.j := by
    rw [sample, Trapezoid.choose, finiteMeet_eq, Sketch.choose]
  rw [he]
  exact ⟨h.1, h.2.1, h.2.2.1, fun u => h.2.2.2 _ ⟨u, rfl⟩⟩

theorem sample_nonempty (c : Trapezoid) {F : Finset Key} (hp : Positive F) (hf : F.Nonempty)
    (h : conflicts F c.band.region = F) : (sample c F).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro he
  have hlt := (sample_spec c hp hf).2.2.2 c (Set.Subset.refl _)
    (by rw [he]; exact disjoint_bot_right)
  rw [h] at hlt
  have hr : (1 : ℝ) ≤ ratio := by
    exact_mod_cast (show 1 ≤ ratio from (by decide : 1 ≤ 2).trans constants.1)
  exact hlt.not_ge (div_le_self (by positivity) hr)

def builder (D : Drawing) : Builder Trapezoid := settings.assemble D

theorem builds {D : Drawing} (hd : Draws (builder D)) : Builds (builder D) :=
  settings.builds geometric hd

theorem indexed_spec {α : Type*} {D : Drawing} (hd : Draws (builder D))
    (L : Finset α) (key : α → Key) (inside outside : α → ℝ)
    (hp : ∀ a ∈ L, 0 < (key a).2) (hn : ∀ a ∈ L, 0 ≤ inside a ∧ 0 ≤ outside a) :
    let r := Trapezoid.solve (builder D) (L.image key)
      (groupedWeight L key inside) (groupedWeight L key outside)
    r.2 = inputScore L key inside outside r.1 ∧ ∀ x, inputScore L key inside outside x ≤ r.2 :=
  settings.indexed_spec geometric hd L key inside outside hp hn

end Construction
end
end Lumii.PlaneCut
