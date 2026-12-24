import Lumii.Driver.Build.Solver
import Lumii.Driver.Unit

/-!
Three input formats for dimension `d+2`. Each program returns the very point
chosen by `answer`, its score and all successful labels in input order.
-/

open Lumii.PlaneCut.Ram Lumii.Reduction

namespace Lumii.Driver.Build

def signedNet (d : ℕ) : Net (Unit × BallRow (d+2)) (BallRow (d+2)) :=
  (Net.refl (Unit × BallRow (d+2))).snd

def weightedNet (d : ℕ) : Net (Unit × Vec (d+2) × ℝ) (BallRow (d+2)) :=
  let A := Unit × Vec (d+2) × ℝ
  let i := (Net.refl A).snd
  i.fst.pair ((Net.one A).pair ((Net.bool A true).pair i.snd))

def unitNet (d : ℕ) : Net (Unit × Vec (d+2)) (BallRow (d+2)) :=
  let A := Unit × Vec (d+2)
  (Net.refl A).snd.pair ((Net.one A).pair ((Net.bool A true).pair (Net.one A)))

def signedProgram (d : ℕ) : Scan.Machine := generate d (signedNet d)

def weightedProgram (d : ℕ) : Scan.Machine := generate d (weightedNet d)

def unitProgram (d : ℕ) : Scan.Machine := generate d (unitNet d)

private structure Signed (D : ℕ) where
  n : ℕ
  p : Fin n → Vec D
  r : Fin n → ℝ
  s : Fin n → Bool
  w : Fin n → ℝ
  hw : ∀ i, 0 ≤ w i

theorem signed_run (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (p : Fin n → Vec (d+2)) (r : Fin n → ℝ)
      (s : Fin n → Bool) (w : Fin n → ℝ), (∀ i, 0 ≤ r i) → (∀ i, 0 ≤ w i) →
      let z := answer d p r s w
      z.2 = balls p r s w z.1 ∧ (∀ y, balls p r s w y ≤ z.2) ∧
        RunsOn (signedProgram d) (start () (fun i => (p i,r i,s i,w i)))
          (finish z.1 z.2 ((List.finRange n).filter (hits p r s z.1)))
          (C * (n+1)^(d+2)) (C * (n+1)) := by
  let X := Signed (d+2)
  let b := ballRows (fun x : X => x.p) (fun x => x.r) (fun x => x.s) (fun x => x.w)
  have i := Net.Rep.refl (fun t : Σ x : X, Fin x.n => ((),b t.1 t.2))
  obtain ⟨C,hC,h⟩ := generate_spec (n := fun x : X => x.n) d (signedNet d) b
    (fun x => x.p) (fun x => x.r) (fun x => x.s) (fun x => x.w) (fun x => x.hw) i.snd
  refine ⟨C,hC,fun n p r s w hr hw => ?_⟩
  obtain ⟨he,hm⟩ := answer_spec d p r s w hr hw
  exact ⟨he,hm,h ⟨n,p,r,s,w,hw⟩⟩

private theorem direct {X B : Type} [Pack B] {m : X → ℕ} (d : ℕ)
    (u : Net (Unit × B) (BallRow (d+2)))
    (b : (x : X) → Fin (m x) → B) (p : (x : X) → Fin (m x) → Vec (d+2))
    (w : (x : X) → Fin (m x) → ℝ) (hw : ∀ x i, 0 ≤ w x i)
    (hc : u.Rep (fun t : Σ x, Fin (m x) => ((),b t.1 t.2))
      (fun t => (p t.1 t.2,1,true,w t.1 t.2))) :
    ∃ C : ℕ, 0 < C ∧ ∀ x,
      let z := answer d (p x) (fun _ => 1) (fun _ => true) (w x)
      z.2 = weight (p x) (w x) z.1 ∧ (∀ y, weight (p x) (w x) y ≤ z.2) ∧
        RunsOn (generate d u) (start () (b x)) (finish z.1 z.2 (covered (p x) z.1))
          (C * (m x+1)^(d+2)) (C * (m x+1)) := by
  obtain ⟨C,hC,h⟩ := generate_spec (n := m) d u b p (fun _ _ => 1) (fun _ _ => true) w hw hc
  refine ⟨C,hC,fun x => ?_⟩
  let z := answer d (p x) (fun _ => 1) (fun _ => true) (w x)
  have he : balls (p x) (fun _ => 1) (fun _ => true) (w x) = weight (p x) (w x) := by
    funext y
    simp [weight,balls,ballHit]
  have hf : (List.finRange (m x)).filter (hits (p x) (fun _ => 1) (fun _ => true) z.1) =
      covered (p x) z.1 := by
    unfold hits covered
    congr 1
  have hs : z.2 = weight (p x) (w x) z.1 ∧ ∀ y, weight (p x) (w x) y ≤ z.2 := by
    rw [← he]
    exact answer_spec _ _ _ _ _ (fun _ => zero_le_one) (hw x)
  refine ⟨hs.1,hs.2,?_⟩
  rw [← hf]
  exact h x

private structure Weighted (D : ℕ) where
  n : ℕ
  p : Fin n → Vec D
  w : Fin n → ℝ
  hw : ∀ i, 0 ≤ w i

theorem weighted_run (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (p : Fin n → Vec (d+2)) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
      let z := answer d p (fun _ => 1) (fun _ => true) w
      z.2 = weight p w z.1 ∧ (∀ y, weight p w y ≤ z.2) ∧
        RunsOn (weightedProgram d) (start () (fun i => (p i,w i))) (finish z.1 z.2 (covered p z.1))
          (C * (n+1)^(d+2)) (C * (n+1)) := by
  let X := Weighted (d+2)
  let b (x : X) (i : Fin x.n) := (x.p i,x.w i)
  let view := fun t : Σ x : X, Fin x.n => ((),b t.1 t.2)
  have i := (Net.Rep.refl view).snd
  obtain ⟨C,hC,h⟩ := direct (m := fun x : X => x.n) d (weightedNet d) b (fun x => x.p)
    (fun x => x.w) (fun x => x.hw)
    (i.fst.pair ((Net.Rep.one view).pair ((Net.Rep.bool view true).pair i.snd)))
  exact ⟨C,hC,fun n p w hw => h ⟨n,p,w,hw⟩⟩

theorem unit_run (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (p : Fin n → Vec (d+2)),
      let z := answer d p (fun _ => 1) (fun _ => true) (fun _ => 1)
      z.2 = ((covered p z.1).length : ℝ) ∧ (∀ y, ((covered p y).length : ℝ) ≤ z.2) ∧
        RunsOn (unitProgram d) (start () p) (finish z.1 z.2 (covered p z.1))
          (C * (n+1)^(d+2)) (C * (n+1)) := by
  let X := Σ n : ℕ, Fin n → Vec (d+2)
  let view := fun t : Σ x : X, Fin x.1 => ((),t.1.2 t.2)
  have i := (Net.Rep.refl view).snd
  obtain ⟨C,hC,h⟩ := direct (m := fun x : X => x.1) d (unitNet d) (fun x => x.2)
    (fun x => x.2) (fun _ _ => 1) (fun _ _ => zero_le_one)
    (i.pair ((Net.Rep.one view).pair ((Net.Rep.bool view true).pair (Net.Rep.one view))))
  refine ⟨C,hC,fun n p => ?_⟩
  simpa only [weight_one,unitProgram] using h ⟨n,p⟩

end Lumii.Driver.Build
