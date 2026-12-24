import Lumii.OneCall.Transfer
import Lumii.Tangent.Estimates
import Lumii.Tangent.Depth

/-!
A single planar answer determines a maximum over the finite chart.
Comparing with the pole then solves the problem on the entire sphere.
-/

open Lumii.SphereChart Lumii.CapTransfer Lumii.SphereDepth
open scoped Classical

namespace Lumii.Tangent
noncomputable section

variable {I : Type} [Fintype I] (a : I → Space) (b w : I → ℝ) (r : ℝ)

def correct (p : Plane × ℝ) : Prop :=
  p.2 = depth a b w r p.1 ∧ ∀ x, depth a b w r x ≤ p.2

def finite (p : Plane × ℝ) : Space × ℝ :=
  (lift (OneCall.decode (fence a b r) (shift a b r) p.1),
    fullWeight a b w + (p.2 - (farWeight a b w + total a b w)))

theorem finite_spec (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i)
    (hw : ∀ i, 0 ≤ w i) (hr : 0 < r)
    (hs : ∀ i j, slot a b i ≠ slot a b j → 4 * r < dist (slot a b i) (slot a b j))
    (p : Plane × ℝ) (hp : correct a b w r p) :
    let z := finite a b w r p
    ‖z.1‖ = 1 ∧ z.2 = capWeight a b w z.1 ∧
      ∀ x, capWeight a b w (lift x) ≤ z.2 := by
  let d := fence a b r
  let v := shift a b r
  let y := OneCall.decode d v p.1
  have hd : 0 < d := OneCall.bound_pos _ _
  have hmax : ∀ x, depth a b w r x ≤ depth a b w r p.1 :=
    fun x => (hp.2 x).trans hp.1.le
  simp only [depth_eq] at hmax
  have hg (x : Plane) : 0 ≤ hits a b w x := by
    rw [hits_eq, singletonLiftWeight_eq_tipWeight]
    exact tipWeight_nonneg _ _ _ hw _
  obtain ⟨hval, hm⟩ := copies_spec (regularSideWeight a b w) (second a b w r)
    (hits a b w) (farWeight a b w) (total a b w) d v hd (OneCall.offset_far hd)
    (fun x hx => ⟨(far a b w r x hx).1, (far a b w r x hx).2.1⟩)
    hg (under a b w r hw) (exact_at a b w r hr hs) p.1 hmax
  have hscore : p.2 = farWeight a b w + total a b w +
      (regularSideWeight a b w y + hits a b w y) :=
    hp.1.trans ((depth_eq a b w r p.1).trans hval)
  have he (x : Plane) :
      capWeight a b w (lift x) =
        fullWeight a b w + (regularSideWeight a b w x + hits a b w x) := by
    rw [capWeight_lift_eq a b w hoff, hits_eq a b w x, add_assoc]
  have hz : (finite a b w r p).2 = capWeight a b w (lift y) := by
    change fullWeight a b w + (p.2 - (farWeight a b w + total a b w)) = _
    rw [hscore, he, add_sub_cancel_left]
  refine ⟨norm_lift _, hz, fun x => ?_⟩
  rw [hz, he, he]
  exact add_le_add_right (hm x) _

def pick (p : Plane × ℝ) :=
  PlaneCut.best (finite a b w r p) (north, capWeight a b w north)

theorem pick_spec (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i)
    (hw : ∀ i, 0 ≤ w i) (hr : 0 < r)
    (hs : ∀ i j, slot a b i ≠ slot a b j → 4 * r < dist (slot a b i) (slot a b j))
    (p : Plane × ℝ) (hp : correct a b w r p) :
    let z := pick a b w r p
    ‖z.1‖ = 1 ∧ z.2 = capWeight a b w z.1 ∧
      ∀ u, ‖u‖ = 1 → capWeight a b w u ≤ z.2 := by
  let f := finite a b w r p
  let pole := (north, capWeight a b w north)
  obtain ⟨hu, he, hm⟩ := finite_spec a b w r hoff hw hr hs p hp
  have hv : ‖(pick a b w r p).1‖ = 1 ∧
      (pick a b w r p).2 = capWeight a b w (pick a b w r p).1 := by
    unfold pick
    rcases PlaneCut.best_cases f pole with h | h
    · rw [show PlaneCut.best _ _ = f from h]
      exact ⟨hu, he⟩
    · rw [show PlaneCut.best _ _ = pole from h]
      exact ⟨norm_north, rfl⟩
  refine ⟨hv.1, hv.2, fun u h => ?_⟩
  by_cases hn : u = north
  · rw [hn]
    exact PlaneCut.right_le_best f pole
  · rw [← lift_project h hn]
    exact (hm _).trans (PlaneCut.left_le_best f pole)

def recover (p : Plane × ℝ) : Space × ℝ :=
  let z := pick (OneCall.rotated a b) b w r p
  ((chosenFrame a b).symm z.1, z.2)

/-- Every planar optimum works, including an optimum tied across copies. -/
theorem transfer (L : List I) (hL : ∀ i, i ∈ L) (hw : ∀ i, 0 ≤ w i) :
    let A := OneCall.rotated a b
    let s := scale A b L
    Fintype.card (I × Bool) = Fintype.card I * 2 ∧
      (∀ j, 0 < square A b s j) ∧
      (∀ j, 0 ≤ inside A b w j ∧ 0 ≤ exterior A b w j) ∧
      ∀ p : Plane × ℝ, correct A b w s p →
        let z := recover a b w s p
        ‖z.1‖ = 1 ∧ z.2 = capWeight a b w z.1 ∧
          ∀ x, ‖x‖ = 1 → capWeight a b w x ≤ z.2 := by
  let A := OneCall.rotated a b
  let s := scale A b L
  let e := chosenFrame a b
  have hoff := Reduction.frame_off a b
  obtain ⟨hr, hsep⟩ := scale_spec A b L hL
  refine ⟨by rw [Fintype.card_prod, Fintype.card_bool],
    positive A b s hoff hr, nonnegative A b w hw, fun p hp => ?_⟩
  let y := pick A b w s p
  obtain ⟨hu, he, hm⟩ := pick_spec A b w s hoff hw hr hsep p hp
  refine ⟨(e.symm.norm_map y.1).trans hu, he.trans ?_, fun x hx => ?_⟩
  · have h := capWeight_frame e a b w (e.symm y.1)
    rw [e.apply_symm_apply] at h
    exact h
  · exact (capWeight_frame e a b w x).symm.le.trans (hm (e x) ((e.norm_map x).trans hx))

end
end Lumii.Tangent
