import Lumii.PlaneCut.Reduce.Table
import Lumii.PlaneCut.Reduce.Pad
import Lumii.PlaneCut.Run

/-! Compute every heavy-mask term from the finite row, using only
the compressed keys. The proof compares against the set formulation. -/

namespace Lumii.PlaneCut.Reduce.Table
noncomputable section
open scoped Classical

def pickerDiv (a b : ℝ) : ℝ :=
  if b = 0 then 0 else a / b

def rowMass (pool : Finset Key) (w : Key → ℝ) (x : List Key) : ℝ :=
  ∑ k ∈ pool.filter (fun k => x.contains k), w k

def rowMiss (pool : Finset Key) (w : Key → ℝ) (ρ n : ℕ) (P x : List Key) : ℝ :=
  let m := rowMass pool w x
  if pickerDiv 1 (4 * (ρ : ℝ)) < m then
    if P.all (fun k => !x.contains k) then (1 - m)^n else 0
  else 0

def rowsPotential (c : Trapezoid) (ρ t : ℕ) (L : List Key) (X : List (List Key))
    (n : ℕ) (P : List Key) : ℝ :=
  let pool := L.toFinset
  let w := weight L
  let r := finiteMeet c.band.region
  (X.map (rowMiss pool w ρ n P)).sum +
    pickerDiv (Sample.pairMean pool w r n P (Sample.pairsIn r P))
      (Sample.scale t (Sample.rate pool w r))

def pickRows (c : Trapezoid) (ρ j : ℕ) (L : List Key) (X : List (List Key)) : Finset Key :=
  if h : L.toFinset.Nonempty then
    (Sample.greedy L.toFinset h (rowsPotential c ρ (4 * ρ * j) L X) (4 * ρ * j) []).toFinset
  else ∅

private theorem pickerDiv_eq (a b : ℝ) : pickerDiv a b = a / b := by
  by_cases h : b = 0 <;> simp [pickerDiv, h]

private theorem rowMass_eq (pool : Finset Key) (w : Key → ℝ) (x : List Key) :
    rowMass pool w x = Sample.mass pool w (↑x.toFinset : Set Key) := by
  unfold rowMass Sample.mass
  congr 1
  ext k
  simp

private theorem rowMiss_eq (pool : Finset Key) (w : Key → ℝ) (ρ n : ℕ) (P x : List Key) :
    rowMiss pool w ρ n P x =
      if 1 / (4 * (ρ : ℝ)) < Sample.mass pool w (↑x.toFinset : Set Key) then
        Sample.missMean pool w (↑x.toFinset : Set Key) n P
      else 0 := by
  have hm : P.all (fun k => !x.contains k) = true ↔
      Sample.missed (↑x.toFinset : Set Key) P := by
    simp [List.all_eq_true, Sample.missed]
  simp only [rowMiss, pickerDiv_eq, rowMass_eq, Sample.missMean, hm]

private theorem rowsPotential_eq (c : Trapezoid) (ρ t : ℕ) (L : List Key) (X : List (List Key))
    (h : (supports X).Nodup) :
    rowsPotential c ρ t L X =
      Sample.potential L.toFinset (weight L) (finiteMeet c.band.region)
        ((⟨L.toFinset, weight L, (supports X).toFinset⟩ : Sketch).heavy ρ) t := by
  funext n P
  unfold rowsPotential Sample.potential Sketch.heavy
  dsimp only
  rw [pickerDiv_eq, Finset.sum_filter, List.sum_toFinset _ h]
  simp only [supports, List.map_map]
  congr 3
  exact funext (rowMiss_eq L.toFinset (weight L) ρ n P)

theorem pickRows_eq (c : Trapezoid) (ρ j : ℕ) (L : List Key) (X : List (List Key))
    (h : (supports X).Nodup) :
    pickRows c ρ j L X = c.choose ⟨L.toFinset, weight L, (supports X).toFinset⟩ ρ j := by
  unfold pickRows Trapezoid.choose Sample.draws
  dsimp only
  rw [rowsPotential_eq c ρ (4 * ρ * j) L X h]

end
end Lumii.PlaneCut.Reduce.Table
