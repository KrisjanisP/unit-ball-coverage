import Lumii.Driver.CapCall

/-!
Fold over all labels using a given cap program at the leaves. The
returned point may be any optimizer. The length of every subproblem
is the original length, so the complexity functions need no regularity.
-/

open Lumii.Reduction Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver
noncomputable section

def sectionTime (T : ℕ → ℕ) (d n : ℕ) := (T n + (n+1)) * (n+1)^d

theorem sectionTime_linear (T : ℕ → ℕ) (d n : ℕ) : n+1 ≤ sectionTime T d n :=
  (Nat.le_add_left (n+1) (T n)).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem sectionTime_pos (T : ℕ → ℕ) (d n : ℕ) : 0 < sectionTime T d n :=
  (Nat.succ_pos n).trans_le (sectionTime_linear T d n)

theorem sectionTime_zero (T : ℕ → ℕ) : sectionTime T 0 = fun i => T i + (i+1) := by
  funext i
  simp [sectionTime]

theorem sectionTime_succ (T : ℕ → ℕ) (d : ℕ) :
    sectionTime T (d+1) = fun i => sectionTime T d i * (i+1) := by
  funext i
  rw [sectionTime,sectionTime,pow_succ,Nat.mul_assoc]

variable {X : Type} {n : X → ℕ} {P : Machine} {T S : ℕ → ℕ}

theorem sphereWith (hP : CapOracle P T S) (d : ℕ) (u : (x : X) → Fin (n x) → Vec (d+3))
    (b w : (x : X) → Fin (n x) → ℝ) (hw : ∀ x i, 0 ≤ w x i) :
    ∃ z : X → Vec (d+3) × ℝ, (∀ x, CapBest (u x) (b x) (w x) (z x)) ∧
      Evaluates (sectionTime T d) S (blank X) (tape (order n) (capRows u b w)) z := by
  induction d generalizing X with
  | zero =>
    rw [sectionTime_zero]
    exact capCall (n := n) hP u b w hw
  | succ d ih =>
    let rows₀ := capRows u b w
    let Y := Σ x, Fin (n x)
    let m (t : Y) := n t.1
    let a (t : Y) := rows₀ t.1 t.2
    let v (t : Y) := sectionNormal (a t).1 (a t).2.1
    let c (t : Y) := sectionLevel (a t).1 (a t).2.1
    let sub (t : Y) (j : Fin (m t)) := down (v t) (c t) (u t.1 j)
    let rhs (t : Y) (j : Fin (m t)) := shiftBound (v t) (c t) (u t.1 j) (b t.1 j)
    let wt (t : Y) := w t.1
    let old (t : Y) := rows₀ t.1
    obtain ⟨z,hz,recCall⟩ := ih (n := m) sub rhs wt (fun t => hw t.1)
    have i := Circuit.refl (fun r : Σ t, Fin (m t) => (a r.1,old r.1 r.2))
    have hv := i.fst.fst.sectionNormal i.fst.snd.fst
    have hc := i.fst.fst.sectionLevel i.fst.snd.fst
    have step : Evaluates (sectionTime T d) S a (tape (order m) old) z :=
      Evaluates.onTape (order m) (sectionTime_linear T d)
        (recCall.before (Circuit.unit a) (sectionTime_pos T d))
        ((hv.down hc i.snd.fst).pair
          ((hv.shiftBound hc i.snd.fst i.snd.snd.fst).pair i.snd.snd.snd))
    let f (x : X) (j : Fin (n x)) := retag (rim (v ⟨x,j⟩) (c ⟨x,j⟩)) (z ⟨x,j⟩)
    have j := Circuit.refl (fun t => (a t,z t))
    have jv := j.fst.fst.sectionNormal j.fst.snd.fst
    have jc := j.fst.fst.sectionLevel j.fst.snd.fst
    have body : Evaluates (sectionTime T d) S a (tape (order m) old) (fun t => f t.1 t.2) :=
      step.after ((jv.rim jc j.snd.fst).pair j.snd.snd) (sectionTime_pos T d)
    have first := probeCaps (order n) (order_all n) u b w (Circuit.axis (blank X) (d+3))
    refine ⟨fun x => scan (axis,caps (u x) (b x) (w x) axis) (order n x) (f x),
      fun x => cap_scan (u x) (b x) (w x) (hw x) (fun i => z ⟨x,i⟩) (fun i => hz ⟨x,i⟩),?_⟩
    rw [sectionTime_succ]
    exact offersWith (b := rows₀) (offer := f) (sectionTime_pos T d) (order n)
      (first.linear S (fun k => Nat.le_mul_of_pos_left _ (sectionTime_pos T d k))) body

theorem placementWith (hP : CapOracle P T S) (d : ℕ) (p : (x : X) → Fin (n x) → Vec (d+2))
    (r : (x : X) → Fin (n x) → ℝ) (s : (x : X) → Fin (n x) → Bool)
    (w : (x : X) → Fin (n x) → ℝ) (hr : ∀ x i, 0 ≤ r x i) (hw : ∀ x i, 0 ≤ w x i) :
    ∃ z : X → Vec (d+2) × ℝ,
      (∀ x, (z x).2 = balls (p x) (r x) (s x) (w x) (z x).1 ∧
        ∀ y, balls (p x) (r x) (s x) (w x) y ≤ (z x).2) ∧
      Evaluates (sectionTime T d) S (blank X) (tape (order n) (ballRows p r s w)) z := by
  cases d with
  | zero =>
    rw [sectionTime_zero]
    exact liftedCall (n := n) hP p r s w hr hw
  | succ d =>
    let rows₀ := ballRows p r s w
    let Y := Σ x, Fin (n x)
    let m (t : Y) := n t.1
    let a (t : Y) := rows₀ t.1 t.2
    let sub (t : Y) := anchorA (p t.1) (r t.1) (s t.1) t.2
    let rhs (t : Y) := anchorB (p t.1) (r t.1) (s t.1) t.2
    let wt (t : Y) := w t.1
    let old (t : Y) := rows₀ t.1
    obtain ⟨z,hz,recCall⟩ := sphereWith (n := m) hP d sub rhs wt (fun t => hw t.1)
    have i := Circuit.refl (fun t : Σ t, Fin (m t) => (a t.1,old t.1 t.2))
    have norm := i.fst.fst.ballNormal i.fst.snd.fst i.snd.fst i.snd.snd.snd.fst
    have threshold := i.fst.fst.ballThreshold i.fst.snd.fst i.snd.fst
      i.snd.snd.fst i.snd.snd.snd.fst
    have step : Evaluates (sectionTime T d) S a (tape (order m) old) z :=
      Evaluates.onTape (order m) (sectionTime_linear T d)
        (recCall.before (Circuit.unit a) (sectionTime_pos T d))
        (norm.pair (threshold.pair i.snd.snd.snd.snd))
    let f x i := retag (atSphere (p x i) (r x i)) (z ⟨x,i⟩)
    have j := Circuit.refl (fun t => (a t,z t))
    have body : Evaluates (sectionTime T d) S a (tape (order m) old) (fun t => f t.1 t.2) :=
      step.after ((j.fst.fst.atSphere j.fst.snd.fst j.snd.fst).pair j.snd.snd)
        (sectionTime_pos T d)
    have first := probeBalls (order n) (order_all n) p r s w (Circuit.vzero (blank X) (d+3))
    refine ⟨fun x => scan (0,balls (p x) (r x) (s x) (w x) 0) (order n x) (f x),
      fun x => ball_scan (p x) (r x) (s x) (w x) (hr x) (hw x)
        (fun i => z ⟨x,i⟩) (fun i => hz ⟨x,i⟩),?_⟩
    rw [sectionTime_succ]
    exact offersWith (b := rows₀) (offer := f) (sectionTime_pos T d) (order n)
      (first.linear S (fun k => Nat.le_mul_of_pos_left _ (sectionTime_pos T d k))) body

end
end Lumii.Driver
