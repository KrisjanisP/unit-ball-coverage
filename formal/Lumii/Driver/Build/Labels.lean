import Lumii.Driver.Labels
import Lumii.Driver.Build.Ball
import Lumii.Driver.Build.Header
import Lumii.Driver.Build.Scan

/-! Compile the forward flag scan and the return pass that emits zero-based labels. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite Lumii.Reduction

namespace Lumii.Driver.Build

variable {X A B : Type} [Pack A] [Pack B] {n : X → ℕ}

private def labelsInit (A : Type) [Pack A] : Net (ℝ × A) (ℝ × ℝ × A) :=
  let i := Net.refl (ℝ × A)
  i.fst.pair i

private def labelsStep (u : Net (A × B) Bool) :
    Net ((ℝ × A) × Unit × Unit × B) (Unit × Bool × Unit) :=
  let i := Net.refl ((ℝ × A) × Unit × Unit × B)
  let unit := Net.unit ((ℝ × A) × Unit × Unit × B)
  unit.pair (((i.fst.snd.pair i.snd.snd.snd).trans u).pair unit)

def Net.labels (u : Net (A × B) Bool) : Part :=
  (labelsInit A).header.seq ((labelsStep u).forward.seq Driver.emitCode)

theorem labels (a : X → A) (b : (x : X) → Fin (n x) → B) (f : (x : X) → Fin (n x) → Bool)
    {u : Net (A × B) Bool}
    (hc : u.Rep (fun t : Σ x, Fin (n x) => (a t.1,b t.1 t.2)) (fun t => f t.1 t.2)) :
    Executes 1 n (layout a (tape (order n) b))
      (fun x s => ⟨words (a x) ++ s,indices (f x),[],[]⟩) u.labels := by
  let t (x : X) := (n x : ℝ)
  let view (x : X) := (t x,a x)
  let V := tape (order n) b
  let F (x : X) := ((List.finRange (n x)).map (f x)).reverse
  have j := Net.Rep.refl view
  have init := (j.fst.pair j).header V 1
  have pass := Build.forward (u := labelsStep u) (order n) view (blank X) (fun _ _ => ()) b f
    (fun _ _ => ()) (fun _ _ _ => ()) (by
      let input := fun r : Σ x, Unit × Fin (n x) => (view r.1,r.2.1,(),b r.1 r.2.2)
      have i := Net.Rep.refl input
      have bit := (i.fst.snd.pair i.snd.snd.snd).trans
        (hc.pull (fun r : Σ x, Unit × Fin (n x) => ⟨r.1,r.2.2⟩))
      exact (Net.Rep.unit input).pair (bit.pair (Net.Rep.unit input)))
  have post := Driver.emitCode_spec a F
  refine Executes.seq (v := fun x s =>
    ⟨t x :: (t x :: (words (a x) ++ s)),rows (V x),[],[]⟩)
    (init.congr ?_ ?_ ?_) (Executes.seq (v := fun x s =>
      ⟨t x :: (words (a x) ++ s),[],rows (F x),[]⟩)
      (pass.congr ?_ ?_ ?_) (post.congr ?_ ?_ ?_)) <;>
    intros <;> simp [len,order,layout,frame,V,t,view,F,blank,tape,emit_indices,indices]

private def reportNet (d : ℕ) : Net ((Vec d × ℝ) × BallRow d) Bool :=
  let i := Net.refl ((Vec d × ℝ) × BallRow d)
  (i.snd.fst.ballHit i.snd.snd.fst i.snd.snd.snd.fst i.fst.fst).decide

def reportCode (d : ℕ) : Part :=
  (reportNet d).labels

theorem report {d : ℕ} (p : (x : X) → Fin (n x) → Vec d) (r : (x : X) → Fin (n x) → ℝ)
    (s : (x : X) → Fin (n x) → Bool) (w : (x : X) → Fin (n x) → ℝ)
    (z : X → Vec d × ℝ) :
    Executes 1 n (layout z (tape (order n) (ballRows p r s w)))
      (fun x suffix => ⟨words (z x) ++ suffix,indices (hits (p x) (r x) (s x) (z x).1),[],[]⟩)
      (reportCode d) := by
  classical
  have i := Net.Rep.refl (fun t : Σ x, Fin (n x) => (z t.1,ballRows p r s w t.1 t.2))
  exact Build.labels (u := reportNet d) z (ballRows p r s w) (fun x => hits (p x) (r x) (s x) (z x).1)
    (i.snd.fst.ballHit i.snd.snd.fst i.snd.snd.snd.fst i.fst.fst).decide

end Lumii.Driver.Build
