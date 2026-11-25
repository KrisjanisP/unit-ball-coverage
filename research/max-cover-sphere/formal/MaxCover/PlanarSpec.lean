import Lumii.PlanarCandidates
import MaxCover.SphereSpec

open Lumii.SphereChart Lumii.SpatialCoverage Lumii.PlanarCandidates
noncomputable section
namespace MaxCover.PlanarSpec

def c0 : Plane := WithLp.toLp 2 ![2, 0]
def c1 : Plane := WithLp.toLp 2 ![2, 2]
def touch : Plane := WithLp.toLp 2 ![2, 1]
def right0 : Plane := WithLp.toLp 2 ![3, 0]
def right1 : Plane := WithLp.toLp 2 ![3, 2]

def family : CircleFamily (Fin 2) where
  active := Finset.univ
  center := fun i => if i = 0 then c0 else c1
  radiiSq := fun _ => 1
  inside := fun _ => true
  positive := by simp

theorem touch_labels : family.labels touch = Finset.univ := by
  classical
  ext i
  fin_cases i <;> norm_num [CircleFamily.labels, family, touch, c0, c1, norm_sq_plane]

theorem solver_labels : family.labels (solve (group family)) = Finset.univ := by
  classical
  have h := (solve_spec (group family)).2 touch
  rw [grouped_score_eq, grouped_score_eq, touch_labels] at h
  apply Finset.eq_univ_of_card
  simpa using Nat.le_antisymm (Finset.card_le_univ _) h

theorem unique_touch (x : Plane) (h : family.labels x = Finset.univ) : x = touch := by
  classical
  have ha : (0 : Fin 2) ∈ family.labels x := by rw [h]; simp
  have hb : (1 : Fin 2) ∈ family.labels x := by rw [h]; simp
  simp only [CircleFamily.labels, Finset.mem_filter, Finset.mem_univ, true_and,
    family, Fin.isValue, ↓reduceIte] at ha hb
  rw [norm_sq_plane] at ha hb
  simp [c0, c1] at ha hb
  have hx : x 0 = 2 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 1 - 2)]
  have hy : x 1 = 1 := by nlinarith [sq_nonneg (x 0 - 2)]
  ext i
  fin_cases i <;> simp [touch, hx, hy]

theorem solver_eq_touch : solve (group family) = touch :=
  unique_touch _ solver_labels

theorem solver_regression :
    solve (group family) = touch ∧ (group family).score (solve (group family)) = 2 ∧
    solve (group family) ≠ 0 ∧ solve (group family) ≠ right0 ∧
    solve (group family) ≠ right1 := by
  refine ⟨solver_eq_touch, ?_, ?_, ?_, ?_⟩
  · rw [grouped_score_eq, solver_labels]; decide
  all_goals rw [solver_eq_touch]; intro h; have h' := congrArg (fun x : Plane => x 1) h; norm_num [touch, right0, right1] at h'

theorem walk_actual :
    (place (fun F => solve (group F)) MaxCover.SphereSpec.walk).center = north ∧
    (place (fun F => solve (group F)) MaxCover.SphereSpec.walk).count = 3 ∧
    (place (fun F => solve (group F)) MaxCover.SphereSpec.walk).indices = Finset.univ :=
  MaxCover.SphereSpec.walk_place _ (grouped_solver_exact solve exact_on_groups)

#print axioms unique_touch
#print axioms solver_regression
#print axioms walk_actual
end MaxCover.PlanarSpec
