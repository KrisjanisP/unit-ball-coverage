import Lumii.PlaneCut.Reduce.Compress
import Lumii.PlaneCut.Charges

/-!
Use the compressed list as a distribution on its distinct keys. Both
query families are tested on slots; the sampler gets a single weight for
each key and the final masks restricted to the same pool.
-/

open Lumii.SphereChart

namespace Lumii.PlaneCut
noncomputable section
open scoped Classical

namespace Reduce

structure Geometric (C : Catalogue Key) : Prop where
  child : ∀ c : Trapezoid, C.query {k | c.reaches k}
  pair : ∀ (c : Trapezoid) (q : Key), C.query {k | finiteMeet c.band.region q k}

variable {C : Catalogue Key}

def Parameters.sketch (p : Parameters C) (F : Finset Key) : Sketch :=
  let L := C.compress p.ρ F
  ⟨L.toFinset, weight L, C.masks L⟩

theorem Parameters.summary (p : Parameters C) (hc : Geometric C) (c : Trapezoid)
    {F : Finset Key} (hp : Positive F) (hf : F.Nonempty) :
    (p.sketch F).pool.card ≤ 2 ^ C.rootExp p.ρ ∧
      Approximates (p.sketch F) F c.band.region
        (fun U => U ∈ Set.range (fun u : Trapezoid => u.band.region)) p.ρ p.j (weight (pad F)) := by
  let L := C.compress p.ρ F
  have hr : 0 < p.ρ := lt_of_lt_of_le (by decide : 0 < 2) p.ratio
  obtain ⟨hlen, _, hm, hweight⟩ := pad_spec F hf
  obtain ⟨sub, hn, hb, he⟩ := C.compress_spec p.ρ hr F hf
  have hpad : ∀ k ∈ pad F, k ∈ F := fun k => (hm k).mp
  have hsub : ∀ k ∈ L, k ∈ F := fun k hk => hpad k (sub.subset hk)
  have hpool : L.toFinset ⊆ F := fun k hk => hsub k (List.mem_toFinset.mp hk)
  refine ⟨(List.toFinset_card_le L).trans hb, hpool, ?_, ?_, ?_, ?_, ?_, ?_,
    fun k hk => (hweight k hk).1, fun k hk => (hweight k hk).2, ?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := List.length_pos_iff_exists_mem.mp hn
    exact ⟨k, List.mem_toFinset.mpr hk⟩
  · intro k _ h
    have hk : k ∉ L := fun hmem => h (List.mem_toFinset.mpr hmem)
    exact weight_of_not_mem hk
  · intro k _
    change 0 ≤ weight L k
    unfold weight
    positivity
  · exact sum_weight L L.toFinset (fun _ hk => List.mem_toFinset.mpr hk) hn
  · exact (Nat.mul_le_mul_left 4 (C.mask_bound hr hb)).trans_lt p.budget
  · exact sum_weight (pad F) F hpad (by rw [hlen]; positivity)
  · intro k _
    have h := he _ (hc.pair c k)
    rw [finiteMeet_eq, freq_eq _ F hpad, freq_eq L F hsub] at h
    exact h
  · rintro _ ⟨u, rfl⟩ _
    have h := he _ (hc.child u)
    have eq : F.filter (fun k => k ∈ {k | u.reaches k}) = conflicts F u.band.region := by
      ext k
      rw [Finset.mem_filter]
      exact ⟨fun h => (u.reaches_iff h.1 (hp k h.1)).mp h.2, fun h =>
        ⟨conflicts_subset h, (u.reaches_iff (conflicts_subset h) (hp k (conflicts_subset h))).mpr h⟩⟩
    rw [freq_eq _ F hpad, freq_eq L F hsub, eq] at h
    exact h
  · rintro _ ⟨u, rfl⟩ _
    obtain ⟨E, hE, h⟩ := C.covers L _ (hc.child u)
    refine ⟨E, hE, fun k hk => ?_⟩
    exact (h k (List.mem_toFinset.mp hk)).symm.trans (u.reaches_iff (hpool hk) (hp k (hpool hk)))

end Reduce

def Trapezoid.square (r : ℝ) : Trapezoid :=
  let a := if 0 < r then r else 1
  have ha : 0 < a := by unfold a; split <;> first | assumption | norm_num
  ⟨⟨-a, a, by linarith, fun _ => -a, fun _ => a, continuous_const, continuous_const,
    fun _ _ => by linarith⟩, .flat (-a), .flat a, rfl, rfl, trivial, trivial⟩

theorem Trapezoid.square_region (r : ℝ) (hr : 0 < r) :
    (Trapezoid.square r).band.region = box (-r) r r := by
  simp only [square, ite_eq_left hr]
  rfl

/-- Only the drawing routines and their feature constant are left to supply. -/
structure Drawing where
  factor : ℕ
  features : Finset Key → Trapezoid → List Feature
  pieces : Finset Key → Trapezoid → List Trapezoid

namespace Reduce
variable {C : Catalogue Key}

def Parameters.assemble (p : Parameters C) (D : Drawing) : Builder Trapezoid where
  ρ := p.ρ
  j := p.j
  capacity := 2 ^ C.rootExp p.ρ
  factor := D.factor
  cell c := c.band.region
  probe c := c.band.probe
  square := Trapezoid.square
  compress _ := p.sketch
  features := D.features
  pieces := D.pieces

theorem Parameters.builds (p : Parameters C) (hc : Geometric C) {D : Drawing}
    (hd : Draws (p.assemble D)) : Builds (p.assemble D) := by
  refine ⟨hd, p.ratio, p.power, p.coefficient, ?_⟩
  intro c F hp hf _
  obtain ⟨size, approx⟩ := p.summary hc c hp hf
  exact ⟨size, _, approx⟩

theorem Parameters.indexed_spec {α : Type*} (p : Parameters C) (hc : Geometric C)
    {D : Drawing} (hd : Draws (p.assemble D))
    (L : Finset α) (key : α → Key) (inside outside : α → ℝ)
    (hp : ∀ a ∈ L, 0 < (key a).2) (hn : ∀ a ∈ L, 0 ≤ inside a ∧ 0 ≤ outside a) :
    let r := Trapezoid.solve (p.assemble D) (L.image key)
      (groupedWeight L key inside) (groupedWeight L key outside)
    r.2 = inputScore L key inside outside r.1 ∧ ∀ x, inputScore L key inside outside x ≤ r.2 :=
  Trapezoid.indexed_spec (p.builds hc hd) ⟨fun _ => rfl, fun _ => rfl⟩
    L key inside outside hp hn

end Reduce
end
end Lumii.PlaneCut
