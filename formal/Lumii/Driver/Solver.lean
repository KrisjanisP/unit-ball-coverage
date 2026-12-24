import Lumii.Driver.Recursive
import Lumii.Driver.Interface
import Lumii.Reduction.Schedule

/-!
The same device and constant work for every length and every legal
instance in a fixed dimension. `compile` permits a fixed-width input
transformation; the signed-ball interface uses the original rows.
-/

open Lumii.PlaneCut.Ram.Scan Lumii.Reduction

namespace Lumii.Driver
noncomputable section
open scoped Classical

def answer {m : ℕ} (d : ℕ) (p : Fin m → Vec (d+2)) (r : Fin m → ℝ)
    (s : Fin m → Bool) (w : Fin m → ℝ) :=
  (place (List.finRange m) d p r s).run w

theorem compile {X A B : Type} [Pack A] [Pack B] {n : X → ℕ} (d : ℕ)
    (a : X → A) (b : (x : X) → Fin (n x) → B) (p : (x : X) → Fin (n x) → Vec (d+2))
    (r : (x : X) → Fin (n x) → ℝ) (s : (x : X) → Fin (n x) → Bool)
    (w : (x : X) → Fin (n x) → ℝ) (hw : ∀ x i, 0 ≤ w x i)
    (hc : Circuit (fun t : Σ x, Fin (n x) => (a t.1,b t.1 t.2))
      (fun t => ballRows p r s w t.1 t.2)) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧ ∀ x,
      let z := answer d (p x) (r x) (s x) (w x)
      RunsOn M (start (a x) (b x))
        (finish z.1 z.2 ((List.finRange (n x)).filter (hits (p x) (r x) (s x) z.1)))
        (C * (n x + 1)^(d+2)) (C * (n x + 1)) := by
  let z x := answer d (p x) (r x) (s x) (w x)
  let V := tape (order n) (ballRows p r s w)
  have pre := prepare (a := a) (b := b) (c := ballRows p r s w) hc
  have main : Computes (d+2) (blank X) V z :=
    placementMachine (order n) (order_all n) d p r s w hw
  have body : Flow (d+2) n (layout (blank X) V) (layout z V) :=
    Flow.congr main (by simp [len,V,order]) (fun _ _ => rfl) (fun _ _ => rfl)
  have last := report p r s w z
  exact external (a := a) (b := b) (z := z) (f := fun x => hits (p x) (r x) (s x) (z x).1)
    ((pre.weaken (by omega)).seq (body.seq (last.weaken (by omega))))

theorem answer_spec {m : ℕ} (d : ℕ) (p : Fin m → Vec (d+2)) (r : Fin m → ℝ)
    (s : Fin m → Bool) (w : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i) :
    let z := answer d p r s w
    z.2 = balls p r s w z.1 ∧ ∀ x, balls p r s w x ≤ z.2 :=
  place_spec _ (fun i => List.mem_finRange i) d p r s w hr hw

/-- Every weight assignment uses the same arithmetic script. The script
and the machine return the same point as well as the same score. -/
theorem answer_schedule {m : ℕ} (d : ℕ) (p : Fin m → Vec (d+2)) (r : Fin m → ℝ)
    (s : Fin m → Bool) (hr : ∀ i, 0 ≤ r i) :
    ∃ Q : WeightScript.Code (Vec (d+2)) (Fin m),
      (Q.cost : ℝ) ≤
        (WeightScript.planFactor+8) * ((4+3*d : ℕ) : ℝ) * ((m:ℝ)+1)^(d+2) ∧
      ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → Q.run w 0 (0,-1) = answer d p r s w := by
  refine ⟨(place (List.finRange m) d p r s).compile,?_⟩
  simpa only [Fintype.card_fin,answer] using
    placement_schedule (List.finRange m) (by simp) (fun i => List.mem_finRange i) d p r s hr

private structure Instance (D : ℕ) where
  n : ℕ
  p : Fin n → Vec D
  r : Fin n → ℝ
  s : Fin n → Bool
  w : Fin n → ℝ
  hw : ∀ i, 0 ≤ w i

theorem signed_ball_machine (D : ℕ) (hD : 2 ≤ D) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p : Fin n → Vec D) (r : Fin n → ℝ) (s : Fin n → Bool) (w : Fin n → ℝ),
        (∀ i, 0 ≤ r i) → (∀ i, 0 ≤ w i) →
        ∃ x : Vec D, (∀ y, balls p r s w y ≤ balls p r s w x) ∧
          RunsOn M (start () (fun i => (p i,r i,s i,w i)))
            (finish x (balls p r s w x) ((List.finRange n).filter (hits p r s x)))
            (C * (n+1)^D) (C * (n+1)) := by
  obtain ⟨d,rfl⟩ : ∃ d, D = d+2 := ⟨D-2,by omega⟩
  let X := Instance (d+2)
  let b := ballRows (fun x : X => x.p) (fun x => x.r) (fun x => x.s) (fun x => x.w)
  have i := Circuit.refl (fun t : Σ x : X, Fin x.n => ((),b t.1 t.2))
  obtain ⟨M,C,hC,h⟩ := compile (n := fun x : X => x.n) d (blank X) b
    (fun x => x.p) (fun x => x.r) (fun x => x.s) (fun x => x.w) (fun x => x.hw) i.snd
  refine ⟨M,C,hC,fun n p r s w hr hw => ?_⟩
  obtain ⟨he,hm⟩ := answer_spec d p r s w hr hw
  refine ⟨(answer d p r s w).1,fun y => (hm y).trans he.le,?_⟩
  rw [← he]
  exact h ⟨n,p,r,s,w,hw⟩

end
end Lumii.Driver
