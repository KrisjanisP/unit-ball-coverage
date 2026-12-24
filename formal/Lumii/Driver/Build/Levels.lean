import Lumii.Driver.Build.Branch
import Lumii.Driver.Build.Iterate
import Lumii.Driver.Build.Restrict
import Lumii.Driver.Build.Rows

/-!
Build the two dimension recurrences from fixed base commands. The syntax
depends only on those commands and the dimension. The representation proofs
allow a different finite label family at each recursive call.
-/

open Lumii.Reduction Lumii.SphereChart
open scoped Classical

namespace Lumii.Driver.Build

def PlaneRep (p : Cmd Unit (Plane × ℝ)) : Prop :=
  ∀ {X : Type} {I : X → Type} [∀ x, Fintype (I x)]
    (L : (x : X) → List (I x)) (_ : Enumerates L)
    (q : (x : X) → I x → Plane) (r : (x : X) → I x → ℝ)
    (s : (x : X) → I x → Bool) (w : (x : X) → I x → ℝ) (_ : ∀ x i, 0 ≤ w x i),
    p.Rep 2 (blank X) (tape L (ballRows q r s w))
      (fun x => (planeBase (L x) (q x) (r x) (s x)).run (w x))

def CapRep (p : Cmd Unit (Space × ℝ)) : Prop :=
  ∀ {X : Type} {I : X → Type} [∀ x, Fintype (I x)]
    (L : (x : X) → List (I x)) (_ : Enumerates L)
    (u : (x : X) → I x → Space) (b w : (x : X) → I x → ℝ) (_ : ∀ x i, 0 ≤ w x i),
    p.Rep 2 (blank X) (tape L (capRows u b w))
      (fun x => (capBase (L x) (u x) (b x)).run (w x))

def sphereCode (cap : Cmd Unit (Space × ℝ)) (d : ℕ) : Cmd Unit (Vec (d+3) × ℝ) :=
  match d with
  | 0 => cap
  | d+1 =>
    let first := (Net.axis Unit (d+3)).probeCaps
    let a := Net.refl (CapRow (d+4))
    let i := Net.refl (CapRow (d+4) × CapRow (d+4))
    let row := (i.fst.fst.down i.fst.snd.fst i.snd.fst).pair
      ((i.fst.fst.shiftBound i.fst.snd.fst i.snd.fst i.snd.snd.fst).pair i.snd.snd.snd)
    let step := ((sphereCode cap d).before (Net.unit (CapRow (d+4)))).onTape row
    let j := Net.refl (CapRow (d+4) × Vec (d+3) × ℝ)
    let lift := step.after ((j.fst.fst.rim j.fst.snd.fst j.snd.fst).pair j.snd.snd)
    let skip := first.before (Net.unit (CapRow (d+4)))
    first.offers ((a.fst.eligible a.snd.fst).branch lift skip)

def placementCode (plane : Cmd Unit (Plane × ℝ)) (cap : Cmd Unit (Space × ℝ))
    (d : ℕ) : Cmd Unit (Vec (d+2) × ℝ) :=
  match d with
  | 0 => plane
  | d+1 =>
    let i := Net.refl (BallRow (d+3) × BallRow (d+3))
    let norm := i.fst.fst.ballNormal i.fst.snd.fst i.snd.fst i.snd.snd.snd.fst
    let threshold := i.fst.fst.ballThreshold i.fst.snd.fst i.snd.fst
      i.snd.snd.fst i.snd.snd.snd.fst
    let row := norm.pair (threshold.pair i.snd.snd.snd.snd)
    let step := ((sphereCode cap d).before (Net.unit (BallRow (d+3)))).onTape row
    let j := Net.refl (BallRow (d+3) × Vec (d+3) × ℝ)
    let body := step.after ((j.fst.fst.atSphere j.fst.snd.fst j.snd.fst).pair j.snd.snd)
    (Net.vzero Unit (d+3)).probeBalls.offers body

variable {X : Type} {I : X → Type} [∀ x, Fintype (I x)]

theorem sphereMachine {cap : Cmd Unit (Space × ℝ)} (hc : CapRep cap)
    (L : (x : X) → List (I x)) (hL : Enumerates L)
    (d : ℕ) (u : (x : X) → I x → Vec (d+3))
    (b w : (x : X) → I x → ℝ) (hw : ∀ x i, 0 ≤ w x i) :
    (sphereCode cap d).Rep (d+2) (blank X) (tape L (capRows u b w))
      (fun x => (sphere (L x) d (u x) (b x)).run (w x)) := by
  induction d generalizing X with
  | zero => exact hc L hL u b w hw
  | succ d ih =>
    let rows₀ := capRows u b w
    let T := Σ x, I x
    let J (t : T) := I t.1
    let order (t : T) := L t.1
    let a (t : T) := rows₀ t.1 t.2
    let sub (t : T) := restrictA (u t.1) (b t.1) t.2
    let rhs (t : T) := restrictB (u t.1) (b t.1) t.2
    let wt (t : T) := w t.1
    let old (t : T) := rows₀ t.1
    let result (t : T) := (sphere (L t.1) d (sub t) (rhs t)).run (wt t)
    have recCall := ih (I := J) order (fun t => hL t.1) sub rhs wt (fun t => hw t.1)
    have i := Net.Rep.refl (fun r : Σ t, J t => (a r.1,old r.1 r.2))
    have step := Build.onTape (b := old) order (by omega) (recCall.before (Net.Rep.unit a))
      ((i.fst.fst.down i.fst.snd.fst i.snd.fst).pair
        ((i.fst.fst.shiftBound i.fst.snd.fst i.snd.fst i.snd.snd.fst).pair i.snd.snd.snd))
    let back (t : T) := retag (rim (a t).1 (a t).2.1) (result t)
    have j := Net.Rep.refl (fun t => (a t,result t))
    have lift := step.after ((j.fst.fst.rim j.fst.snd.fst j.snd.fst).pair j.snd.snd)
    let first x := (capProbe (u x) (b x)).run (w x)
    have base := probeCaps L hL u b w (Net.Rep.axis (blank X) (d+3))
    have skip := ((base.pull (fun t : T => t.1)).before (Net.Rep.unit a)).weaken
      (j := d+2) (by omega)
    have ok := (Net.Rep.refl a).fst.eligible (Net.Rep.refl a).snd.fst
    let f x i := if eligible (u x i) (b x i) then back ⟨x,i⟩ else first x
    have body := ok.branch lift skip
    apply (Build.offers (b := rows₀) (offer := f) L (base.weaken (by omega)) body).congr
    intro x
    rw [sphere,Search.run]
    apply congrArg (scan (first x) (L x))
    funext l
    dsimp only [f]
    split
    · exact (Search.run_map ..).symm
    · rfl

theorem placementMachine {plane : Cmd Unit (Plane × ℝ)} {cap : Cmd Unit (Space × ℝ)}
    (hp : PlaneRep plane) (hc : CapRep cap)
    (L : (x : X) → List (I x)) (hL : Enumerates L)
    (d : ℕ) (p : (x : X) → I x → Vec (d+2))
    (r : (x : X) → I x → ℝ) (s : (x : X) → I x → Bool) (w : (x : X) → I x → ℝ)
    (hw : ∀ x i, 0 ≤ w x i) :
    (placementCode plane cap d).Rep (d+2) (blank X) (tape L (ballRows p r s w))
      (fun x => (place (L x) d (p x) (r x) (s x)).run (w x)) := by
  cases d with
  | zero => exact hp L hL p r s w hw
  | succ d =>
    let rows₀ := ballRows p r s w
    let T := Σ x, I x
    let J (t : T) := I t.1
    let order (t : T) := L t.1
    let a (t : T) := rows₀ t.1 t.2
    let sub (t : T) := anchorA (p t.1) (r t.1) (s t.1) t.2
    let rhs (t : T) := anchorB (p t.1) (r t.1) (s t.1) t.2
    let wt (t : T) := w t.1
    let old (t : T) := rows₀ t.1
    let result (t : T) := (sphere (L t.1) d (sub t) (rhs t)).run (wt t)
    have recCall := sphereMachine (I := J) hc order (fun t => hL t.1) d sub rhs wt
      (fun t => hw t.1)
    have i := Net.Rep.refl (fun r : Σ t, J t => (a r.1,old r.1 r.2))
    have norm := i.fst.fst.ballNormal i.fst.snd.fst i.snd.fst i.snd.snd.snd.fst
    have threshold := i.fst.fst.ballThreshold i.fst.snd.fst i.snd.fst
      i.snd.snd.fst i.snd.snd.snd.fst
    have step := Build.onTape (b := old) order (by omega) (recCall.before (Net.Rep.unit a))
      (norm.pair (threshold.pair i.snd.snd.snd.snd))
    let f x i := retag (atSphere (p x i) (r x i)) (result ⟨x,i⟩)
    have j := Net.Rep.refl (fun t => (a t,result t))
    have body := step.after ((j.fst.fst.atSphere j.fst.snd.fst j.snd.fst).pair j.snd.snd)
    have first := probeBalls L hL p r s w (Net.Rep.vzero (blank X) (d+3))
    apply (Build.offers (b := rows₀) (offer := f) L (first.weaken (by omega)) body).congr
    intro x
    rw [place,Search.run]
    simp only [Search.run_map,Search.run]
    rfl

end Lumii.Driver.Build
