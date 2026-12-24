import Lumii.Driver.Solver

/-!
Translation consensus for supplied correspondences. The matrix is
provided once per instance. The reduction also works if it is singular.
-/

open Lumii.SphereChart Lumii.Reduction Lumii.PlaneCut.Ram.Scan
open scoped InnerProductSpace

namespace Lumii.Driver.Consensus
noncomputable section
open scoped Classical

abbrev Matrix3 := Space × Space × Space

def act (R : Matrix3) (p : Space) : Space :=
  WithLp.toLp 2 ![⟪R.1,p⟫_ℝ,⟪R.2.1,p⟫_ℝ,⟪R.2.2,p⟫_ℝ]

variable {n : ℕ}

def vote (R : Matrix3) (p q : Fin n → Space) (i : Fin n) := q i - act R (p i)

def inliers (R : Matrix3) (p q : Fin n → Space) (r : Fin n → ℝ) (t : Space) :=
  (List.finRange n).filter (fun i => decide (‖act R (p i) + t - q i‖ ≤ r i))

def score (R : Matrix3) (p q : Fin n → Space) (r w : Fin n → ℝ) (t : Space) :=
  ∑ i, if ‖act R (p i) + t - q i‖ ≤ r i then w i else 0

theorem residual (R : Matrix3) (p q : Fin n → Space) (i : Fin n) (t : Space) :
    dist t (vote R p q i) = ‖act R (p i) + t - q i‖ := by
  rw [dist_eq_norm,vote]
  congr 1
  abel

theorem act_circuit {X A : Type} [Pack A] {a : X → A} {R : X → Matrix3}
    {p : X → Space} (hR : Circuit a R) (hp : Circuit a p) :
    Circuit a (fun x => act (R x) (p x)) := by
  apply Circuit.vec.mpr
  intro i
  fin_cases i
  · exact hR.fst.inner hp
  · exact hR.snd.fst.inner hp
  · exact hR.snd.snd.inner hp

private structure Data where
  n : ℕ
  R : Matrix3
  p : Fin n → Space
  q : Fin n → Space
  r : Fin n → ℝ
  w : Fin n → ℝ
  hw : ∀ i, 0 ≤ w i

/-- A single cubic-time, linear-space ROM accepts the matrix and raw pairs,
with their separate closed tolerances and nonnegative weights. -/
theorem translation_machine :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (R : Matrix3) (p q : Fin n → Space) (r w : Fin n → ℝ),
        (∀ i, 0 ≤ r i) → (∀ i, 0 ≤ w i) →
        ∃ t : Space, (∀ y, score R p q r w y ≤ score R p q r w t) ∧
          RunsOn M (start R (fun i => (p i,q i,r i,w i)))
            (finish t (score R p q r w t) (inliers R p q r t))
            (C * (n+1)^3) (C * (n+1)) := by
  let b (x : Data) (i : Fin x.n) := (x.p i,x.q i,x.r i,x.w i)
  let view := fun t : Σ x : Data, Fin x.n => (t.1.R,b t.1 t.2)
  have i := Circuit.refl view
  have site := i.snd.snd.fst.vsub (act_circuit i.fst i.snd.fst)
  have tail := i.snd.snd.snd
  obtain ⟨M,C,hC,h⟩ := compile (n := Data.n) 1 Data.R b (fun x => vote x.R x.p x.q)
    Data.r (fun _ _ => true) Data.w Data.hw
    (site.pair (tail.fst.pair ((Circuit.bool view true).pair tail.snd)))
  refine ⟨M,C,hC,fun n R p q r w hr hw => ?_⟩
  let z := answer 1 (vote R p q) r (fun _ => true) w
  have eq : balls (vote R p q) r (fun _ => true) w = score R p q r w := by
    funext y
    simp [balls,ballHit,score,residual]
  have hitsEq : (List.finRange n).filter (hits (vote R p q) r (fun _ => true) z.1) =
      inliers R p q r z.1 := by
    unfold hits inliers
    congr 1
    funext l
    simp [ballHit,residual]
  have optimal : z.2 = score R p q r w z.1 ∧ ∀ y, score R p q r w y ≤ z.2 := by
    rw [← eq]
    exact answer_spec _ _ _ _ _ hr hw
  refine ⟨z.1,fun y => (optimal.2 y).trans optimal.1.le,?_⟩
  rw [← optimal.1,← hitsEq]
  exact h ⟨n,R,p,q,r,w,hw⟩

end
end Lumii.Driver.Consensus
