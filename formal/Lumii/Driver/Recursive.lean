import Lumii.Driver.Branch
import Lumii.Driver.CapMachine
import Lumii.Driver.PlaneBase
import Lumii.Driver.Restrict

/-!
Compile the two dimension recurrences by induction. The index family
`I` can vary with the input, so each compiled block and its cost constant
work for all input sizes simultaneously.
-/

open Lumii.Reduction
open scoped Classical

namespace Lumii.Driver
noncomputable section

variable {X : Type} {I : X → Type} [∀ x, Fintype (I x)]
  (L : (x : X) → List (I x)) (hL : Enumerates L)

include hL

theorem sphereMachine (d : ℕ) (u : (x : X) → I x → Vec (d+3))
    (b w : (x : X) → I x → ℝ) (hw : ∀ x i, 0 ≤ w x i) :
    Computes (d+2) (blank X) (tape L (capRows u b w))
      (fun x => (sphere (L x) d (u x) (b x)).run (w x)) := by
  induction d generalizing X with
  | zero => exact capMachine L hL u b w hw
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
    have recCall : Computes (d+2) (blank T) (tape order (capRows sub rhs wt)) result :=
      ih (I := J) order (fun t => hL t.1) sub rhs wt (fun t => hw t.1)
    have i := Circuit.refl (fun r : Σ t, J t => (a r.1,old r.1 r.2))
    have step : Computes (d+2) a (tape order old) result :=
      Computes.onTape order (by omega) (recCall.before (Circuit.unit a))
        ((i.fst.fst.down i.fst.snd.fst i.snd.fst).pair
          ((i.fst.fst.shiftBound i.fst.snd.fst i.snd.fst i.snd.snd.fst).pair i.snd.snd.snd))
    let back (t : T) := retag (rim (a t).1 (a t).2.1) (result t)
    have j := Circuit.refl (fun t => (a t,result t))
    have lift : Computes (d+2) a (tape order old) back :=
      step.after ((j.fst.fst.rim j.fst.snd.fst j.snd.fst).pair j.snd.snd)
    let first x := (capProbe (u x) (b x)).run (w x)
    have base : Computes 1 (blank X) (tape L rows₀) first :=
      probeCaps L hL u b w (Circuit.axis (blank X) (d+3))
    have skip : Computes (d+2) a (tape order old) (fun t => first t.1) :=
      ((base.pull (fun t : T => t.1)).before (Circuit.unit a)).weaken (by omega)
    have ok := (Circuit.refl a).fst.eligible (Circuit.refl a).snd.fst
    let f x i := if eligible (u x i) (b x i) then back ⟨x,i⟩ else first x
    have body : Computes (d+2) a (tape order old) (fun t => f t.1 t.2) := ok.branch lift skip
    apply (offers (b := rows₀) (offer := f) L (base.weaken (by omega)) body).congr
    intro x
    rw [sphere,Search.run]
    apply congrArg (scan (first x) (L x))
    funext l
    dsimp only [f]
    split
    · exact (Search.run_map ..).symm
    · rfl

theorem placementMachine (d : ℕ) (p : (x : X) → I x → Vec (d+2))
    (r : (x : X) → I x → ℝ) (s : (x : X) → I x → Bool) (w : (x : X) → I x → ℝ)
    (hw : ∀ x i, 0 ≤ w x i) :
    Computes (d+2) (blank X) (tape L (ballRows p r s w))
      (fun x => (place (L x) d (p x) (r x) (s x)).run (w x)) := by
  cases d with
  | zero => exact plane L hL p r s w hw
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
    have recCall : Computes (d+2) (blank T) (tape order (capRows sub rhs wt)) result :=
      sphereMachine (I := J) order (fun t => hL t.1) d sub rhs wt (fun t => hw t.1)
    have i := Circuit.refl (fun t : Σ t, J t => (a t.1,old t.1 t.2))
    have norm := i.fst.fst.ballNormal i.fst.snd.fst i.snd.fst i.snd.snd.snd.fst
    have threshold := i.fst.fst.ballThreshold i.fst.snd.fst i.snd.fst
      i.snd.snd.fst i.snd.snd.snd.fst
    have step : Computes (d+2) a (tape order old) result :=
      Computes.onTape order (by omega) (recCall.before (Circuit.unit a))
        (norm.pair (threshold.pair i.snd.snd.snd.snd))
    let f x i := retag (atSphere (p x i) (r x i)) (result ⟨x,i⟩)
    have j := Circuit.refl (fun t => (a t,result t))
    have body : Computes (d+2) a (tape order old) (fun t => f t.1 t.2) :=
      step.after ((j.fst.fst.atSphere j.fst.snd.fst j.snd.fst).pair j.snd.snd)
    have first := probeBalls L hL p r s w (Circuit.vzero (blank X) (d+3))
    apply (offers (b := rows₀) (offer := f) L (first.weaken (by omega)) body).congr
    intro x
    rw [place,Search.run]
    simp only [Search.run_map,Search.run]
    rfl

end
end Lumii.Driver
