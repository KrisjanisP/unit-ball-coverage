import Lumii.PlaneCut.Ram.Fast
import Lumii.CapTransfer

/-!
Use the fixed planar machine as a weighted circle solver. The tape
contains ordinary radii; the transfer interface supplies their squares.
-/

open Lumii.SphereChart Lumii.CapTransfer Lumii.PlaneCut Lumii.PlaneCut.Ram

namespace Lumii.MachineCircles
noncomputable section

def clock : ℕ := Fast.factor + Dfs.clock

variable {ι : Type} [Fintype ι] (z : ι → Plane) (q w v : ι → ℝ)

def tape : List Input.Row :=
  Input.rows Finset.univ (fun i => (z i, Real.sqrt (q i))) w v

/-- Time bound from the start of the supplied tape, counting distinct rims. -/
def cost : ℕ :=
  Fast.factor * Fast.bill (Fintype.card ι) +
    Dfs.clock * ((Finset.univ.image (fun i => (z i, q i))).card + 1)^2

theorem cost_le : cost z q ≤ clock * (Fintype.card ι + 1)^2 := by
  have hc : Nat.clog 2 (Fintype.card ι) ≤ Fintype.card ι :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := Fintype.card ι)).le
  have hk : (Finset.univ.image (fun i => (z i, q i))).card ≤ Fintype.card ι :=
    Finset.card_image_le.trans Finset.card_univ.le
  rw [cost, clock, Nat.add_mul]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ _) (Nat.mul_le_mul_left _ _)
  · rw [Fast.bill, sq]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hc 1)
  · exact Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) 2

/-- Read the actual machine at a size-only deadline. On valid inputs the
fallback is unreachable, even for the empty tape. -/
def answer : Plane × ℝ :=
  (Fast.solver.output (Fast.solver.step^[clock * (Fintype.card ι + 1)^2]
    (Store.start (tape z q w v)))).getD (0, 0)

def solve : Plane := (answer z q w v).1

/-- The point and score read at the deadline are common to all tape orders. -/
theorem run_spec (hp : ∀ i, 0 < q i) (hn : ∀ i, 0 ≤ w i ∧ 0 ≤ v i) :
    (answer z q w v).2 = circleScore z q w v (solve z q w v) ∧
    (∀ x, circleScore z q w v x ≤ (answer z q w v).2) ∧
    ∀ {L : List Input.Row}, L.Perm (tape z q w v) →
      ∃ t ≤ cost z q,
        (∀ j ≥ t, Fast.solver.output (Fast.solver.step^[j] (Store.start L)) =
          some (answer z q w v)) ∧
        ∀ i, (Fast.solver.step^[i] (Store.start L)).width ≤
          Fast.words * (Fintype.card ι + 1) := by
  have hr : ∀ i ∈ Finset.univ, 0 < Real.sqrt (q i) :=
    fun i _ => Real.sqrt_pos.mpr (hp i)
  have hsq (i : ι) : Real.sqrt (q i) ^ 2 = q i := Real.sq_sqrt (hp i).le
  -- Radius.depth_eq uses both closed sides at equality.
  have hdepth (x : Plane) :
      Radius.depth Finset.univ z (fun i => Real.sqrt (q i)) w v x = circleScore z q w v x := by
    rw [Radius.depth_eq _ _ _ _ _ hr]
    simp only [hsq, inputScore, circleScore]
  obtain ⟨x, hx, hs⟩ := Fast.indexed Finset.univ z (fun i => Real.sqrt (q i)) w v hr
    (fun i _ => hn i)
  simp only [Finset.card_univ, hsq, hdepth] at hx hs
  obtain ⟨t, ht, ho, _⟩ := hs (List.Perm.refl (tape z q w v))
  have ha : answer z q w v = (x, circleScore z q w v x) := by
    rw [answer, ho _ (ht.trans (cost_le z q))]
    rfl
  rw [solve, ha]
  exact ⟨rfl, hx, fun hl => hs hl⟩

theorem deadline_spec (hp : ∀ i, 0 < q i) (hn : ∀ i, 0 ≤ w i ∧ 0 ≤ v i)
    {L : List Input.Row} (hl : L.Perm (tape z q w v)) :
    (∀ j ≥ clock * (Fintype.card ι + 1)^2,
      Fast.solver.output (Fast.solver.step^[j] (Store.start L)) = some (answer z q w v)) ∧
    ∀ i, (Fast.solver.step^[i] (Store.start L)).width ≤ Fast.words * (Fintype.card ι + 1) := by
  obtain ⟨t, ht, ho, hw⟩ := (run_spec z q w v hp hn).2.2 hl
  exact ⟨fun j hj => ho j (ht.trans ((cost_le z q).trans hj)), hw⟩

theorem answer_spec (hp : ∀ i, 0 < q i) (hn : ∀ i, 0 ≤ w i ∧ 0 ≤ v i) :
    (answer z q w v).2 = circleScore z q w v (solve z q w v) ∧
    ∀ x, circleScore z q w v x ≤ (answer z q w v).2 := by
  obtain ⟨he, hx, _⟩ := run_spec z q w v hp hn
  exact ⟨he, hx⟩

theorem solve_spec : ExactOnWeightedCircles (@solve) := by
  intro ι _ z q w v hp hn x
  obtain ⟨he, hx⟩ := answer_spec z q w v hp hn
  exact (hx x).trans_eq he

end
end Lumii.MachineCircles
