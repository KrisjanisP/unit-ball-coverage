import Lumii.Localize.CostCircle
import Lumii.Localize.CostKeys
import Lumii.Localize.OfferModel

open scoped Classical InnerProductSpace
open Lumii.Reduction Lumii.SphereChart Lumii.SphereDepth Lumii.CapTransfer

namespace Lumii.Localize.Profile
noncomputable section

open private capChart_score from Lumii.Reduction.CapBase

variable {ι : Type} [Fintype ι]

def capMark (a : ι → Space) (b : ι → ℝ) (c : Space) : Option ι → Space
  | none => peak c axis
  | some i => if eligible (a i) (b i) then rimPeak (a i) (b i) c else peak c axis

def framedProfile (L : List ι) (a : ι → Space) (b : ι → ℝ) (c : Space)
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) : Search ι Space :=
  .loop (.planar (capChart a b hoff)) (none :: L.map some) fun i =>
    .probe (capMark a b c i) (fun j => b j ≤ ⟪a j, capMark a b c i⟫_ℝ)

omit [Fintype ι] in
private theorem capMark_unit (a : ι → Space) (b : ι → ℝ) (c : Space) (k : Option ι) :
    ‖capMark a b c k‖ = 1 := by
  have hp := (peak_spec c axis axis_unit).1
  cases k with
  | none => exact hp
  | some i =>
    rw [capMark]
    split
    · exact rimPeak_unit ‹_› c
    · exact hp

omit [Fintype ι] in
private theorem capMark_tip {a : ι → Space} {b : ι → ℝ} (c : Space) {k : ι}
    (hs : IsSingleton a b k) : capMark a b c (some k) = tip (a k) := by
  have he : eligible (a k) (b k) := ⟨hs.1, by rw [hs.2, abs_norm]⟩
  rw [capMark, ite_eq_left he]
  apply (singleton_cap_iff hs.1 (rimPeak_unit he c)).mp
  have hr : ⟪a k, rimPeak (a k) (b k) c⟫_ℝ = b k :=
    rim_eq he.1 he.2 (peak_spec (down (a k) (b k) c) axis axis_unit).1
  exact (hr.trans hs.2).ge

private theorem contact_seen {a : ι → Space} {b : ι → ℝ} (w : ι → ℝ)
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) {y : Space} (hy : ‖y‖ = 1)
    (ht : ¬ ∃ k, IsSingleton a b k ∧ y = tip (a k))
    {i j : ι} (hlo : -‖a i‖ < b i) (hi : ⟪a i, y⟫_ℝ = b i) (hj : ⟪a j, y⟫_ℝ = b j)
    {u : Space} (hu : ‖u‖ = 1) (hui : ⟪a i, u⟫_ℝ = b i) (huj : ⟪a j, u⟫_ℝ < b j) :
    Seen true w (.planar (capChart a b hoff)) (y, caps a b w y) := by
  have regular (k : ι) (hl : -‖a k‖ < b k) (he : ⟪a k, y⟫_ℝ = b k) :
      IsRegular a b k := by
    rcases (cap_iff_cases (a k) (b k) hy).mp he.ge with hf | ⟨hr, _⟩ | ⟨ha, hb, heq⟩
    · exact (hl.not_ge hf).elim
    · exact hr
    · exact (ht ⟨k, ⟨ha, hb⟩, heq⟩).elim
  have hri := regular i hlo hi
  have hrj := regular j (lt_of_le_of_lt (by
    simpa [hu] using (abs_le.mp (abs_real_inner_le_norm (a j) u)).1) huj) hj
  obtain ⟨hn, hpi⟩ := rim_project hoff hri hy hi
  have hpj := (rim_project hoff hrj hy hj).2
  have hz : singletonLiftWeight a b w (project y) = 0 := by
    unfold singletonLiftWeight
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [lift_project hy hn]
    exact ite_eq_right fun h => ht ⟨k, h⟩
  rw [Seen]
  refine ⟨project y, fun _ => ⟨i, j, distinct_keys hoff hri hrj hu hui huj, hpi, hpj⟩,
    Prod.ext (lift_project hy hn).symm ?_⟩
  have score := capWeight_lift_eq a b w hoff (project y)
  rw [lift_project hy hn, hz, add_zero, ← capChart_score a b w hoff] at score
  exact score

theorem framed_complete (L : List ι) (hL : ∀ i, i ∈ L) (a : ι → Space) (b w : ι → ℝ)
    (c : Space) (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) (hw : ∀ i, 0 ≤ w i) :
    Complete (framedProfile L a b c hoff) w (fun x => ‖x‖ = 1) (caps a b w)
      (fun x => -⟪c, x⟫_ℝ) := by
  constructor
  · intro u hu
    simp only [framedProfile, Seen] at hu
    rcases hu with ⟨p, _, rfl⟩ | ⟨k, _, rfl⟩
    · refine ⟨norm_lift p, ?_⟩
      change (capChart a b hoff).score w p ≤ _
      rw [capChart_score]
      exact capWeight_lift_ge a b w hoff hw p
    · exact ⟨capMark_unit a b c k, by simp [sumAt, select, caps]⟩
  · have mark (k : Option ι) : Seen true w (framedProfile L a b c hoff)
        (capMark a b c k, caps a b w (capMark a b c k)) := by
      simp only [framedProfile, Seen]
      exact Or.inr ⟨k, by cases k <;> simp [hL], by simp [sumAt, select, caps]⟩
    intro x hx
    have hd : 2 ≤ Module.finrank ℝ Space := by simp [Space]
    rcases cap_boundary hd a b c axis x axis_unit hx with
      hk | ⟨i, z, ha, hlo, hhi, hz, he, hc, hk⟩
    · exact ⟨_, mark none, caps_mono hw hk, neg_le_neg ((peak_spec c axis axis_unit).2 x hx)⟩
    have hi : eligible (a i) (b i) := ⟨ha, abs_le.mpr ⟨hlo.le, hhi⟩⟩
    obtain ⟨y, hy, hcy, hky, hcase⟩ := circle_descent a b c i hi hz he
    refine ⟨(y, caps a b w y), ?_, (caps_mono hw hk).trans (caps_mono hw hky),
      neg_le_neg (hc.trans hcy)⟩
    rcases hcase with rfl | ⟨j, hiy, hjy, u, hu, hui, huj⟩
    · simpa only [capMark, ite_eq_left hi] using mark (some i)
    by_cases ht : ∃ k, IsSingleton a b k ∧ y = tip (a k)
    · obtain ⟨k, hs, rfl⟩ := ht
      simpa only [capMark_tip c hs] using mark (some k)
    rw [framedProfile, Seen]
    exact Or.inl (contact_seen w hoff hy ht hlo hiy hjy hu hui huj)

end
end Lumii.Localize.Profile
