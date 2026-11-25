import Lumii.CircleGrouping

/-! Regression checks for singleton caps, closed circle sides, and the embedded
three-site walk, together with the general placement and empty-input contracts. -/

open Lumii.SphereChart Lumii.SphereDepth Lumii.SpatialCoverage
open scoped InnerProductSpace
noncomputable section
namespace MaxCover.SphereSpec

def a (_ : Fin 3) : Space := north
def b (i : Fin 3) : ℝ := if i = 0 then 0 else 1

theorem lift_lt (x : Plane) : ⟪north, lift x⟫_ℝ < 1 := by
  have hd : 0 < 1 + (x 0 ^ 2 + x 1 ^ 2) := by positivity
  simp only [inner_space, north, lift, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  simp only [zero_mul, zero_add, one_mul]
  apply (div_lt_one hd).2
  linarith

theorem lift_bound (x : Plane) : (capLabels a b (lift x)).card ≤ 1 := by
  classical
  have hs : capLabels a b (lift x) ⊆ ({0} : Finset (Fin 3)) := by
    intro i hi
    have hi' : b i ≤ ⟪a i, lift x⟫_ℝ := by simpa [capLabels] using hi
    change (if i = 0 then (0 : ℝ) else 1) ≤ ⟪north, lift x⟫_ℝ at hi'
    simp only [Finset.mem_singleton]
    by_contra h
    simp [h] at hi'
    linarith [lift_lt x]
  exact le_trans (Finset.card_le_card hs) (by simp)

theorem north_score : (capLabels a b north).card = 3 := by
  classical
  have h : capLabels a b north = Finset.univ := by
    ext i
    fin_cases i <;> simp [capLabels, a, b, norm_north]
  rw [h]
  decide

def family : CircleFamily (Fin 2) where
  active := Finset.univ
  center := fun _ => 0
  radiiSq := fun _ => 1
  inside := fun i => i = 0
  positive := by simp

def p : Plane := WithLp.toLp 2 ![1, 0]

theorem planar_witness : (planarLabels a b p).card = 1 := by
  classical
  have hn : ‖(WithLp.toLp 2 ![0, 0, 1] : Space)‖ = 1 := norm_north
  have h : planarLabels a b p = {0} := by
    ext i
    simp only [planarLabels, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, a, b, norm_north]
    fin_cases i <;>
      simp [side, circleCenter, radiusSq, norm_sq_plane, p, north, hn]
  rw [h]
  decide

theorem planar_max (x : Plane) :
    (planarLabels a b x).card ≤ (planarLabels a b p).card := by
  classical
  rw [planar_witness]
  have hs : planarLabels a b x ⊆ ({0} : Finset (Fin 3)) := by
    intro i hi
    have hr : |b i| < ‖a i‖ := (Finset.mem_filter.mp hi).2.1
    fin_cases i <;> simp [a, b, norm_north] at hr ⊢
  exact le_trans (Finset.card_le_card hs) (by simp)

theorem p_norm : ‖p‖ ^ 2 = 1 := by simp [norm_sq_plane, p]
theorem boundary_score : (family.labels p).card = 2 := by
  classical
  have h : family.labels p = Finset.univ := by
    ext i
    fin_cases i <;> simp [CircleFamily.labels, family, p_norm]
  rw [h]
  decide

theorem origin_score : (family.labels 0).card = 1 := by
  classical
  have h : family.labels 0 = {0} := by
    ext i
    fin_cases i <;> simp [CircleFamily.labels, family]
  rw [h]
  decide

example : (group family).score p = 2 ∧ (group family).score 0 = 1 := by
  simpa only [grouped_score_eq] using And.intro boundary_score origin_score

theorem fin_place {n : ℕ} (p : Fin n → Space) :
    ∃ r : BallResult (Fin n), r.count = r.indices.card ∧
      (∀ j, j ∈ r.indices ↔ dist r.center (p j) ≤ 1) ∧
      ∀ y : Space, (Finset.univ.filter fun j => dist y (p j) ≤ 1).card ≤ r.count := by
  obtain ⟨solve, hs⟩ := exists_exact_on_circles (ι := Fin n)
  exact ⟨place solve p, place_spec hs p⟩

theorem empty_place (solve : CircleFamily (Fin 0) → Plane) (p : Fin 0 → Space) :
    (place solve p).center = 0 ∧ (place solve p).count = 0 ∧
      (place solve p).indices = ∅ := by
  classical
  simp [place, ballCenter]

def walk : Fin 3 → Space := ![0, WithLp.toLp 2 ![1, 0, 1],
  WithLp.toLp 2 ![-1, 0, 1]]

theorem walk_north (i : Fin 3) : dist north (walk i) ≤ 1 := by
  rw [dist_eq_norm]
  have h := norm_sq_space (north - walk i)
  have hnon := norm_nonneg (north - walk i)
  fin_cases i <;> simp [walk, north] at h hnon ⊢ <;> rcases h with h | h <;> linarith

theorem walk_place (solve : CircleFamily (Fin 3) → Plane)
    (hs : ExactOnCircles solve) :
    (place solve walk).center = north ∧ (place solve walk).count = 3 ∧
      (place solve walk).indices = Finset.univ := by
  classical
  let r := place solve walk
  have spec := place_spec hs walk
  change r.count = r.indices.card ∧ (∀ j, j ∈ r.indices ↔ dist r.center (walk j) ≤ 1) ∧
    ∀ y : Space, (Finset.univ.filter fun j => dist y (walk j) ≤ 1).card ≤ r.count at spec
  have hn : (Finset.univ.filter fun j => dist north (walk j) ≤ 1) = Finset.univ := by
    ext i
    simp [walk_north]
  have hlo : 3 ≤ r.count := by simpa [hn] using spec.2.2 north
  have hhi : r.count ≤ 3 := by
    rw [spec.1]
    exact le_trans (Finset.card_le_univ r.indices) (by decide)
  have hc : r.count = 3 := le_antisymm hhi hlo
  have hi : r.indices = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa [← spec.1] using hc
  have h1 : dist r.center (walk 1) ≤ 1 := spec.2.1 1 |>.mp (by rw [hi]; simp)
  have h2 : dist r.center (walk 2) ≤ 1 := spec.2.1 2 |>.mp (by rw [hi]; simp)
  rw [dist_eq_norm] at h1 h2
  have hs1 := norm_sq_space (r.center - walk 1)
  have hs2 := norm_sq_space (r.center - walk 2)
  simp [walk] at hs1 hs2 h1 h2
  have hz : r.center 0 ^ 2 + r.center 1 ^ 2 + (r.center 2 - 1) ^ 2 ≤ 0 := by
    nlinarith [norm_nonneg (r.center - (WithLp.toLp 2 ![1, 0, 1] : Space)),
      norm_nonneg (r.center - (WithLp.toLp 2 ![-1, 0, 1] : Space))]
  have h0 : r.center 0 = 0 := by nlinarith [sq_nonneg (r.center 1), sq_nonneg (r.center 2 - 1)]
  have h1' : r.center 1 = 0 := by nlinarith [sq_nonneg (r.center 0), sq_nonneg (r.center 2 - 1)]
  have h2' : r.center 2 = 1 := by nlinarith [sq_nonneg (r.center 0), sq_nonneg (r.center 1)]
  refine ⟨?_, hc, hi⟩
  change r.center = north
  ext i
  fin_cases i <;> simp [north, h0, h1', h2']

#print axioms walk_place
#print axioms lift_bound
#print axioms north_score
#print axioms planar_witness
#print axioms planar_max
#print axioms fin_place
#print axioms empty_place
#print axioms boundary_score
#print axioms origin_score
end MaxCover.SphereSpec
