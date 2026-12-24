import Lumii.Reduction.Search
import Lumii.Reduction.Frontier

/-!
The planar base case uses one circle search and probes the centres of all
zero-radius rows. A zero-radius exterior contributes everywhere; only a
zero-radius interior can be missed by the circle search.
-/

open Lumii.SphereChart

namespace Lumii.Reduction
noncomputable section
open scoped Classical

variable {ι : Type} [Fintype ι]

def planeChart (p : ι → Plane) (r : ι → ℝ) (s : ι → Bool) : Chart ι Plane where
  put := id
  center := p
  sq i := if 0 < r i then r i ^ 2 else 1
  pos i := by split <;> positivity
  inside i := 0 < r i ∧ s i = true
  outside i := 0 < r i ∧ s i = false
  full i := r i = 0 ∧ s i = false

def planeBase (L : List ι) (p : ι → Plane) (r : ι → ℝ) (s : ι → Bool) : Search ι Plane :=
  .loop (.planar (planeChart p r s)) (L.filter (fun i => decide (r i = 0)))
    (fun i => .probe (p i) (fun j => ballHit (p j) (r j) (s j) (p i)))

private theorem planeChart_score (p : ι → Plane) (r : ι → ℝ) (s : ι → Bool)
    (w : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (x : Plane) :
    (planeChart p r s).score w x =
      ∑ i, if (r i = 0 ∧ x = p i) ∧ s i = true then 0
        else if ballHit (p i) (r i) (s i) x then w i else 0 := by
  unfold Chart.score sumAt CapTransfer.circleScore
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hr i).eq_or_lt with h | h
  · cases hs : s i <;> by_cases hx : x = p i <;>
      simp [planeChart, select, hs, h.symm, hx, ballHit, dist_nonneg]
  · cases hs : s i <;>
      simp [planeChart, select, hs, h, h.ne', ballHit, dist_eq_norm,
        sq_le_sq₀ (norm_nonneg _) h.le, sq_le_sq₀ h.le (norm_nonneg _)]

theorem planeBase_spec (L : List ι) (hL : ∀ i, i ∈ L) (p : ι → Plane) (r : ι → ℝ)
    (s : ι → Bool) (w : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i) :
    let a := (planeBase L p r s).run w
    a.2 = balls p r s w a.1 ∧ ∀ x, balls p r s w x ≤ a.2 := by
  let C := planeChart p r s
  let Z := L.filter (fun i => decide (r i = 0))
  let B : ι → Search ι Plane := fun i =>
    .probe (p i) (fun j => ballHit (p j) (r j) (s j) (p i))
  let a := (planeBase L p r s).run w
  have hprobe (i : ι) : (B i).run w = (p i, balls p r s w (p i)) := rfl
  obtain ⟨hresult, hchart⟩ := C.result_spec hw
  obtain ⟨hwin, hfirst, hprobes⟩ := Search.loop_spec w (.planar C) Z B
  have hmax (x : Plane) : balls p r s w x ≤ a.2 := by
    by_cases hx : ∃ i, r i = 0 ∧ x = p i
    · obtain ⟨i, hi, rfl⟩ := hx
      have h := hprobes i (by simp [Z, hL i, hi])
      rw [hprobe] at h
      exact h
    · refine le_trans ?_ ((hchart x).trans hfirst)
      have hn (i : ι) : ¬ ((r i = 0 ∧ x = p i) ∧ s i = true) := fun h => hx ⟨i, h.1⟩
      simp only [C, planeChart_score p r s w hr, hn, ↓reduceIte, balls, le_refl]
  have hlower (x : Plane) : C.score w x ≤ balls p r s w x := by
    unfold C
    rw [planeChart_score p r s w hr, balls]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · exact ite_nonneg (hw i) le_rfl
    · exact le_rfl
  refine ⟨le_antisymm ?_ (hmax a.1), hmax⟩
  change a.2 ≤ balls p r s w a.1
  rcases hwin with he | ⟨i, _, he⟩
  · change a = C.result w at he
    have hput (x : Plane) : C.put x = x := rfl
    simp only [he, hresult, hput]
    exact hlower _
  · change a = (B i).run w at he
    rw [he, hprobe]

end
end Lumii.Reduction
