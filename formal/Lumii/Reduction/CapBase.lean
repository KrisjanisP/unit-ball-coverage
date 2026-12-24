import Lumii.Reduction.Search
import Lumii.Reduction.Frontier
import Lumii.CapFrame

/-!
The three-dimensional cap search makes one planar call and probes the pole
and singleton tips. The planar offer need not include singleton weight.
The winning offer is exact because every tip also gets a full probe.
-/

open Lumii.SphereChart Lumii.SphereDepth Lumii.CapTransfer

namespace Lumii.Reduction
noncomputable section
open scoped Classical InnerProductSpace

variable {ι : Type} [Fintype ι]

/-- Keep a row for each label, using a zero-weight unit circle for nonregular caps. -/
def capChart (a : ι → Space) (b : ι → ℝ)
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) : Chart ι Space where
  put := lift
  center i := if IsRegular a b i then regCenter a b i else 0
  sq i := if IsRegular a b i then regRadiusSq a b i else 1
  pos i := by
    split
    · rename_i hr
      exact radiusSq_pos (a i) (b i) hr (hoff i hr)
    · exact zero_lt_one
  inside i := IsRegular a b i ∧ (a i) 2 < b i
  outside i := IsRegular a b i ∧ ¬ (a i) 2 < b i
  full := IsFull a b

private theorem capChart_score (a : ι → Space) (b w : ι → ℝ)
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) (x : Plane) :
    (capChart a b hoff).score w x = fullWeight a b w + regularSideWeight a b w x := by
  unfold Chart.score
  congr 1
  unfold circleScore regularSideWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hr : IsRegular a b i
  · by_cases hi : (a i) 2 < b i <;>
      simp [capChart, select, hr, hi, side, regCenter, regRadiusSq, -not_lt]
  · simp [capChart, select, hr]

def capPoint (a : ι → Space) (b : ι → ℝ) : Option ι → Space
  | none => north
  | some i => if IsSingleton a b i then tip (a i) else north

omit [Fintype ι] in
private theorem capPoint_unit (a : ι → Space) (b : ι → ℝ) (i : Option ι) :
    ‖capPoint a b i‖ = 1 := by
  cases i with
  | none => exact norm_north
  | some i =>
    by_cases hs : IsSingleton a b i
    · simpa only [capPoint, ite_eq_left hs] using norm_tip hs.1
    · simpa only [capPoint, ite_eq_right hs] using norm_north

/-- In admissible coordinates, scan every label in the supplied order. -/
def framed (L : List ι) (a : ι → Space) (b : ι → ℝ)
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) : Search ι Space :=
  .loop (.planar (capChart a b hoff)) (none :: L.map some)
    (fun i => .probe (capPoint a b i) (fun j => b j ≤ ⟪a j, capPoint a b i⟫_ℝ))

private theorem framed_spec (L : List ι) (hL : ∀ i, i ∈ L) (a : ι → Space) (b w : ι → ℝ)
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) (hw : ∀ i, 0 ≤ w i) :
    let r := (framed L a b hoff).run w
    ‖r.1‖ = 1 ∧ r.2 = capWeight a b w r.1 ∧ ∀ x, ‖x‖ = 1 → capWeight a b w x ≤ r.2 := by
  let C := capChart a b hoff
  let pt := capPoint a b
  let body (i : Option ι) : Search ι Space := .probe (pt i) (fun j => b j ≤ ⟪a j, pt i⟫_ℝ)
  let r := (framed L a b hoff).run w
  have probe (i : Option ι) : (body i).run w = (pt i, capWeight a b w (pt i)) := by
    simp [body, Search.run, sumAt, select, capWeight]
  obtain ⟨hwin, hfirst, hprobes⟩ :=
    Search.loop_spec w (.planar C) (none :: L.map some) body
  obtain ⟨he, hplanar⟩ := C.result_spec hw
  have valid : ‖r.1‖ = 1 ∧ r.2 ≤ capWeight a b w r.1 := by
    rcases hwin with h | ⟨i, _, h⟩
    · change r = C.result w at h
      rw [h, he]
      refine ⟨norm_lift _, ?_⟩
      change (capChart a b hoff).score w _ ≤ _
      rw [capChart_score]
      exact capWeight_lift_ge a b w hoff hw _
    · change r = (body i).run w at h
      rw [h, probe]
      exact ⟨capPoint_unit a b i, le_rfl⟩
  have bound : ∀ x, ‖x‖ = 1 → capWeight a b w x ≤ r.2 := by
    have tested (i : Option ι) : capWeight a b w (pt i) ≤ r.2 := by
      have hi : i ∈ none :: L.map some := by cases i <;> simp [hL]
      have h := hprobes i hi
      rw [probe] at h
      exact h
    intro x hx
    by_cases hn : x = north
    · rw [hn]
      exact tested none
    by_cases ht : ∃ i, IsSingleton a b i ∧ x = tip (a i)
    · obtain ⟨i, hs, rfl⟩ := ht
      simpa only [pt, capPoint, ite_eq_left hs] using tested (some i)
    have hz : singletonLiftWeight a b w (project x) = 0 := by
      unfold singletonLiftWeight
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [lift_project hx hn]
      exact ite_eq_right fun h => ht ⟨i, h⟩
    rw [← lift_project hx hn, capWeight_lift_eq a b w hoff, hz, add_zero,
      ← capChart_score a b w hoff]
    exact (hplanar _).trans hfirst
  exact ⟨valid.1, le_antisymm valid.2 (bound r.1 valid.1), bound⟩

theorem frame_off (a : ι → Space) (b : ι → ℝ) :
    ∀ i, IsRegular (fun j => chosenFrame a b (a j)) b i → (chosenFrame a b (a i)) 2 ≠ b i := by
  intro i hr
  apply chosenFrame_off a b i
  change |b i| < ‖chosenFrame a b (a i)‖ at hr
  rwa [LinearIsometryEquiv.norm_map] at hr

/-- Return to the original coordinates without changing any score. -/
def capBase (L : List ι) (a : ι → Space) (b : ι → ℝ) : Search ι Space :=
  (framed L (fun i => chosenFrame a b (a i)) b (frame_off a b)).map (chosenFrame a b).symm

theorem capBase_spec (L : List ι) (hL : ∀ i, i ∈ L) (a : ι → Space) (b w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    let r := (capBase L a b).run w
    ‖r.1‖ = 1 ∧ r.2 = caps a b w r.1 ∧ ∀ x, ‖x‖ = 1 → caps a b w x ≤ r.2 := by
  let e := chosenFrame a b
  let A := fun i => e (a i)
  obtain ⟨hu, he, hm⟩ := framed_spec L hL A b w (frame_off a b) hw
  rw [capBase, Search.run_map]
  let r := (framed L A b (frame_off a b)).run w
  refine ⟨(e.symm.norm_map r.1).trans hu, he.trans ?_, ?_⟩
  · have h := capWeight_frame e a b w (e.symm r.1)
    rw [e.apply_symm_apply] at h
    exact h
  · intro x hx
    exact (capWeight_frame e a b w x).symm.le.trans (hm (e x) ((e.norm_map x).trans hx))

end
end Lumii.Reduction
