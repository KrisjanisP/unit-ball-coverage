import Lumii.Driver.CapMachine

/-! One cap per signed planar ball, including radius zero. -/

open Lumii.SphereChart Lumii.CapTransfer Lumii.Reduction
open scoped Classical

namespace Lumii.Driver
noncomputable section

def liftNormal (z : Plane) (r : ℝ) (s : Bool) : Space :=
  if s then diskNormal z (r ^ 2) else exteriorNormal z (r ^ 2)

def liftThreshold (z : Plane) (r : ℝ) (s : Bool) : ℝ :=
  if s then diskThreshold z (r ^ 2) else exteriorThreshold z (r ^ 2)

variable {ι : Type} [Fintype ι] (p : ι → Plane) (r : ι → ℝ) (s : ι → Bool) (w : ι → ℝ)

theorem signed_lift (hr : ∀ i, 0 ≤ r i) (x : Plane) :
    caps (fun i => liftNormal (p i) (r i) (s i))
      (fun i => liftThreshold (p i) (r i) (s i)) w (lift x) = balls p r s w x := by
  unfold caps balls
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  cases hs : s i <;> simp [hs, liftNormal, liftThreshold, ballHit, dist_eq_norm,
    disk_cap_iff, exterior_cap_iff, sq_le_sq₀ (norm_nonneg _) (hr i),
    sq_le_sq₀ (hr i) (norm_nonneg _)]

theorem signed_project (hr : ∀ i, 0 ≤ r i) {u : Space} (hu : ‖u‖ = 1) :
    balls p r s w (planarPointOfCap p (fun i => (r i) ^ 2 + 1) u) =
      caps (fun i => liftNormal (p i) (r i) (s i))
        (fun i => liftThreshold (p i) (r i) (s i)) w u := by
  by_cases hn : u = north
  · subst u
    rw [planarPointOfCap, ite_eq_left rfl]
    unfold balls caps
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    have hfar := norm_sq_farRight_gt p (fun j => (r j) ^ 2 + 1) (by intro j; positivity) i
    have hgt : r i < ‖farRight p (fun j => (r j) ^ 2 + 1) - p i‖ :=
      (sq_lt_sq₀ (hr i) (norm_nonneg _)).mp (lt_trans (lt_add_one _) hfar)
    rw [inner_north]
    cases hs : s i <;> simp [hs, ballHit, dist_eq_norm, hgt.le, hgt.not_ge, liftNormal,
      liftThreshold, diskNormal, diskThreshold, exteriorNormal, exteriorThreshold] <;> linarith
  · rw [planarPointOfCap, ite_eq_right hn, ← signed_lift p r s w hr, lift_project hu hn]

variable {X A : Type} [Pack A] {a : X → A} {z : X → Plane} {t : X → ℝ} {d : X → Bool}

theorem Circuit.liftNormal (hz : Circuit a z) (ht : Circuit a t) (hd : Circuit a d) :
    Circuit a (fun x => Driver.liftNormal (z x) (t x) (d x)) := by
  have delta := hz.norm.sq.sub ht.sq
  have one := Circuit.one a
  have two := Circuit.two a
  have disk : Circuit a (fun x => diskNormal (z x) (t x ^ 2)) := by
    apply Circuit.vec.mpr
    intro k
    fin_cases k
    · exact two.mul (hz.coord 0)
    · exact two.mul (hz.coord 1)
    · exact delta.sub one
  have ext : Circuit a (fun x => exteriorNormal (z x) (t x ^ 2)) := by
    apply Circuit.vec.mpr
    intro k
    fin_cases k
    · exact two.neg.mul (hz.coord 0)
    · exact two.neg.mul (hz.coord 1)
    · exact one.sub delta
  exact hd.isTrue.cond disk ext

theorem Circuit.liftThreshold (hz : Circuit a z) (ht : Circuit a t) (hd : Circuit a d) :
    Circuit a (fun x => Driver.liftThreshold (z x) (t x) (d x)) := by
  have b := (Circuit.one a).add (hz.norm.sq.sub ht.sq)
  exact hd.isTrue.cond b b.neg

end
end Lumii.Driver
