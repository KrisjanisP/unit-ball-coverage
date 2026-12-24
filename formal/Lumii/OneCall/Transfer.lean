import Lumii.OneCall.Tips
import Lumii.OneCall.Join
import Lumii.Reduction.CapBase

/-!
A single weighted circle instance encodes the regular and singleton
alternatives. A returned score can be decoded by subtracting one offset.
The direct quadratic cap program uses a separate scan for singleton tips.
-/

open Lumii.SphereChart Lumii.CapTransfer Lumii.SphereDepth
open scoped Classical

namespace Lumii.OneCall
noncomputable section

variable {I : Type} [Fintype I] (a : I → Space) (b w : I → ℝ)

abbrev Index := (RegIndex a b ⊕ Unit) ⊕ SecondIndex a b

theorem size : Fintype.card (Index a b) ≤ 2 * Fintype.card I + 1 := by
  have h := card_reg_add_sing_le a b
  have g := card_tipIndex_le_singIndex a b
  simp only [Index, SecondIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_unit]
  omega

variable (r : ℝ)

def bonus := 2 * (totalWeight w + 1)

def center : Index a b → Plane :=
  centers (fun i : RegIndex a b => regCenter a b i.1) (secondCenter a b r)
    (offset (fence a b r))

def square : Index a b → ℝ :=
  fields (fun i : RegIndex a b => regRadiusSq a b i.1) (fence a b r ^ 2)
    (secondQ a b r)

def inside : Index a b → ℝ :=
  fields (fun i : RegIndex a b => regInside a b w i.1) (bonus w)
    (secondInside a b w r)

def extWeight : Index a b → ℝ :=
  fields (fun i : RegIndex a b => regOutside a b w i.1) 0 (secondOutside a b w r)

def depth := circleScore (center a b r) (square a b r) (inside a b w r) (extWeight a b w r)

def valid : Prop :=
  (∀ i, 0 < square a b r i) ∧ (∀ i, 0 ≤ inside a b w r i ∧ 0 ≤ extWeight a b w r i)

def spacing : Prop :=
  0 < r ∧ ∀ t ∈ tipPoints a b, ∀ t' ∈ tipPoints a b, t ≠ t' → 4*r < dist t t'

theorem spacing_exists : ∃ t, spacing a b t :=
  ⟨tipCallRadius a b,tipCallRadius_pos a b,fun _ h _ g => tipCallRadius_sep a b h g⟩

theorem legal (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i)
    (hw : ∀ i, 0 ≤ w i) (hr : 0 < r) : valid a b w r := by
  have hd : 0 < fence a b r := bound_pos _ _
  have hk : 0 ≤ bonus w := by unfold bonus; linarith [totalWeight_nonneg w hw]
  have hq := secondQ_pos a b hoff hr
  have hi := secondInside_nonneg a b w hw r
  have ho := secondOutside_nonneg a b w hw r
  exact ⟨fields_pos (fun i => hq (.inl i)) (pow_pos hd 2) hq,fun j =>
    ⟨fields_nonneg (fun i => hi (.inl i)) hk hi j,
      fields_nonneg (fun i => ho (.inl i)) le_rfl ho j⟩⟩

theorem depth_eq (x : Plane) :
    depth a b w r x =
      joined (regularSideWeight a b w) (boosted a b w r) (bonus w)
        (fence a b r) (offset (fence a b r)) x := by
  unfold depth center square inside extWeight boosted
  have hd : 0 < fence a b r := bound_pos _ _
  rw [combined _ _ _ _ _ _ _ _ _ _ _ hd, funext (circleScore_reg_eq_side a b w)]

def finite (p : Plane × ℝ) : Space × ℝ :=
  (lift (decode (fence a b r) (offset (fence a b r)) p.1),
    fullWeight a b w + (p.2 - (bonus w + outside a b w)))

def correct (p : Plane × ℝ) : Prop :=
  p.2 = depth a b w r p.1 ∧ ∀ x, depth a b w r x ≤ p.2

theorem finite_spec (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i)
    (hw : ∀ i, 0 ≤ w i) (hr : spacing a b r) (p : Plane × ℝ) (hp : correct a b w r p) :
    let z := finite a b w r p
    ‖z.1‖ = 1 ∧ z.2 = capWeight a b w z.1 ∧
      ∀ x, capWeight a b w (lift x) ≤ z.2 := by
  let d := fence a b r
  let v := offset d
  let y := decode d v p.1
  have hd : 0 < d := bound_pos _ _
  have hmax : ∀ x, depth a b w r x ≤ depth a b w r p.1 :=
    fun x => (hp.2 x).trans hp.1.le
  simp only [depth_eq] at hmax
  obtain ⟨hs,hm⟩ := separated (regularSideWeight a b w) (boosted a b w r)
    (tipWeight a b w) (outside a b w) (bonus w) d v hd (offset_far hd)
    (boost_far a b w) (tipWeight_nonneg a b w hw)
    (boost_le a b w hw hr.1 hr.2) (boost_eq a b w hr.1 hr.2) p.1 hmax
  have hscore : p.2 = bonus w + outside a b w +
      (regularSideWeight a b w y + tipWeight a b w y) :=
    hp.1.trans ((depth_eq a b w r p.1).trans hs)
  have he (x : Plane) :
      capWeight a b w (lift x) =
        fullWeight a b w + (regularSideWeight a b w x + tipWeight a b w x) := by
    rw [capWeight_lift_eq a b w hoff, singletonLiftWeight_eq_tipWeight,add_assoc]
  have hz : (finite a b w r p).2 = capWeight a b w (lift y) := by
    change fullWeight a b w + (p.2 - (bonus w + outside a b w)) = _
    rw [hscore,he,add_sub_cancel_left]
  refine ⟨norm_lift _,hz,fun x => ?_⟩
  rw [hz,he,he]
  exact add_le_add_right (hm x) _

def pick (p : Plane × ℝ) :=
  PlaneCut.best (finite a b w r p) (north,capWeight a b w north)

theorem pick_spec (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i)
    (hw : ∀ i, 0 ≤ w i) (hr : spacing a b r) (p : Plane × ℝ) (hp : correct a b w r p) :
    let z := pick a b w r p
    ‖z.1‖ = 1 ∧ z.2 = capWeight a b w z.1 ∧
      ∀ u, ‖u‖ = 1 → capWeight a b w u ≤ z.2 := by
  let f := finite a b w r p
  let pole := (north,capWeight a b w north)
  obtain ⟨hu,he,hm⟩ := finite_spec a b w r hoff hw hr p hp
  have hv : ‖(pick a b w r p).1‖ = 1 ∧
      (pick a b w r p).2 = capWeight a b w (pick a b w r p).1 := by
    unfold pick
    rcases PlaneCut.best_cases f pole with h|h
    · rw [show PlaneCut.best _ _ = f from h]
      exact ⟨hu,he⟩
    · rw [show PlaneCut.best _ _ = pole from h]
      exact ⟨norm_north,rfl⟩
  refine ⟨hv.1,hv.2,fun u h => ?_⟩
  by_cases hn : u = north
  · rw [hn]
    exact PlaneCut.right_le_best f pole
  · rw [← lift_project h hn]
    exact (hm _).trans (PlaneCut.left_le_best f pole)

def rotated (a : I → Space) (b : I → ℝ) := fun i => chosenFrame a b (a i)

def recover (p : Plane × ℝ) : Space × ℝ :=
  let z := pick (rotated a b) b w r p
  ((chosenFrame a b).symm z.1,z.2)

/-- For every valid spacing and every answer to the single planar query,
return an exact cap optimum and its score. The spacing may be obtained by
sorting the two coordinates separately; this theorem does not cost the sort. -/
theorem cap_transfer (hw : ∀ i, 0 ≤ w i) (hr : spacing (rotated a b) b r) :
    let A := rotated a b
    Fintype.card (Index A b) ≤ 2 * Fintype.card I + 1 ∧ valid A b w r ∧
    ∀ p : Plane × ℝ, correct A b w r p →
      let z := recover a b w r p
      ‖z.1‖ = 1 ∧ z.2 = capWeight a b w z.1 ∧
        ∀ x, ‖x‖ = 1 → capWeight a b w x ≤ z.2 := by
  let A := rotated a b
  let e := chosenFrame a b
  have hoff := Reduction.frame_off a b
  refine ⟨size A b,legal A b w r hoff hw hr.1,fun p hp => ?_⟩
  let y := pick A b w r p
  obtain ⟨hu,he,hm⟩ := pick_spec A b w r hoff hw hr p hp
  refine ⟨(e.symm.norm_map y.1).trans hu,he.trans ?_,fun x hx => ?_⟩
  · have h := capWeight_frame e a b w (e.symm y.1)
    rw [e.apply_symm_apply] at h
    exact h
  · exact (capWeight_frame e a b w x).symm.le.trans (hm (e x) ((e.norm_map x).trans hx))

end
end Lumii.OneCall
