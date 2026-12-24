import Lumii.Driver.CountedCall
import Lumii.Driver.CapOracle
import Lumii.Driver.OracleScan
import Lumii.Driver.SignedLift

/-!
Use the optimizer returned by a given cap machine, leaving its input
available for the next scan. In dimension two, lift one signed ball to
one cap even if the radius is zero. This keeps the query length exact.
-/

open Lumii.SphereChart Lumii.CapTransfer Lumii.Reduction Lumii.PlaneCut.Ram.Scan
open scoped Classical

namespace Lumii.Driver
noncomputable section

variable {X : Type} {n : X → ℕ} {P : Machine} {T S : ℕ → ℕ}

theorem capCall (hP : CapOracle P T S) (a : (x : X) → Fin (n x) → Space)
    (b w : (x : X) → Fin (n x) → ℝ) (hw : ∀ x i, 0 ≤ w x i) :
    ∃ z : X → Space × ℝ, (∀ x, CapBest (a x) (b x) (w x) (z x)) ∧
      Evaluates (fun i => T i + (i+1)) S (blank X) (tape (order n) (capRows a b w)) z := by
  choose z hz using fun x => hP (n x) (a x) (b x) (w x) (hw x)
  exact ⟨z,fun x => ⟨(hz x).1,(hz x).2.1,(hz x).2.2.1⟩,
    countedCall (n := n) (P := P) (T := T) (capRows a b w) z (fun x => (hz x).2.2.2)⟩

theorem liftedCall (hP : CapOracle P T S) (p : (x : X) → Fin (n x) → Plane)
    (r : (x : X) → Fin (n x) → ℝ) (s : (x : X) → Fin (n x) → Bool)
    (w : (x : X) → Fin (n x) → ℝ)
    (hr : ∀ x i, 0 ≤ r x i) (hw : ∀ x i, 0 ≤ w x i) :
    ∃ z : X → Plane × ℝ,
      (∀ x, (z x).2 = balls (p x) (r x) (s x) (w x) (z x).1 ∧
        ∀ y, balls (p x) (r x) (s x) (w x) y ≤ (z x).2) ∧
      Evaluates (fun i => T i + (i+1)) S (blank X) (tape (order n) (ballRows p r s w)) z := by
  let a (x : X) (i : Fin (n x)) := liftNormal (p x i) (r x i) (s x i)
  let b (x : X) (i : Fin (n x)) := liftThreshold (p x i) (r x i) (s x i)
  let q (x : X) (i : Fin (n x)) := (r x i) ^ 2 + 1
  let far (x : X) := farRight (p x) (q x)
  let B := ballRows p r s w
  obtain ⟨u,hu,hcap⟩ := capCall (n := n) hP a b w hw
  let z (x : X) : Plane × ℝ := (planarPointOfCap (p x) (q x) (u x).1,(u x).2)
  have ht : ∀ i, i+1 ≤ T i + (i+1) := fun _ => Nat.le_add_left _ _
  have htpos : ∀ i, 0 < T i + (i+1) := fun _ => by omega
  let view := fun t : Σ x, Fin (n x) => ((),B t.1 t.2)
  have i := Circuit.refl view
  have first : Computes 1 (blank X) (tape (order n) B) far := by
    let f (x : X) (k : Fin (n x)) := |p x k 0| + |q x k| + 1
    have sum := total (a := blank X) (b := B) (order n) (order_all n) f
      (((i.snd.fst.coord 0).abs.add (i.snd.snd.fst.sq.add (Circuit.one view)).abs).add
        (Circuit.one view))
    let arg (x : X) := ((),∑ k, f x k)
    exact sum.after (((Circuit.one arg).add (Circuit.refl arg).snd).plane (Circuit.zero arg))
  have ev : Evaluates (fun i => T i + (i+1)) S (blank X) (tape (order n) B) u :=
    Evaluates.onTape (order n) ht hcap
      ((i.snd.fst.liftNormal i.snd.snd.fst i.snd.snd.snd.fst).pair
        ((i.snd.fst.liftThreshold i.snd.snd.fst i.snd.snd.snd.fst).pair i.snd.snd.snd.snd))
  let arg := fun x => (far x,u x)
  have j := Circuit.refl arg
  have v := j.snd.fst
  have hne : Test arg (fun x => (u x).1 ≠ north) :=
    (v.vsub (Circuit.north arg)).nonzero.congr fun _ => not_congr sub_eq_zero
  have den := (Circuit.one arg).sub (v.coord 2)
  have hproj : Circuit arg (fun x => project (u x).1) :=
    ((v.coord 0).div den).plane ((v.coord 1).div den)
  have hpt : Circuit arg (fun x => planarPointOfCap (p x) (q x) (u x).1) :=
    (hne.cond hproj j.fst).congr fun x => by
      by_cases hn : (u x).1 = north <;> simp [planarPointOfCap,arg,far,hn]
  refine ⟨z,fun x => ⟨?_,fun y => ?_⟩,
    (first.linear S ht).seq
      ((ev.before (Circuit.unit far) htpos).after (hpt.pair j.snd.snd) htpos)⟩
  · exact (hu x).2.1.trans (signed_project (p x) (r x) (s x) (w x) (hr x) (hu x).1).symm
  · rw [← signed_lift (p x) (r x) (s x) (w x) (hr x) y]
    exact (hu x).2.2 (lift y) (norm_lift y)

end
end Lumii.Driver
