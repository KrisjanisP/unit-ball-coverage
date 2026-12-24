import Lumii.Driver.Forward
import Lumii.Driver.Rewind
import Lumii.Driver.Build.Ports

/-! Counted forward and return passes compiled from fixed nets. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver.Build

variable {X A H P B C D : Type} [Pack A] [Pack H] [Pack P] [Pack B] [Pack C] [Pack D]
  {I : X → Type}

private def forwardBody (u : Net (A × H × P × B) (H × C × D)) :
    Net ((ℝ × A × H × P) × B × Unit × Unit) ((ℝ × A × H) × Unit × C × D) :=
  let input := Net.refl ((ℝ × A × H × P) × B × Unit × Unit)
  let data := input.fst.snd.snd
  let args := input.fst.snd.fst.pair (data.fst.pair (data.snd.pair input.snd.fst))
  let out := args.trans u
  let header := input.fst.fst.pair (input.fst.snd.fst.pair out.fst)
  header.pair (input.snd.snd.fst.pair out.snd)

def Net.forward (u : Net (A × H × P × B) (H × C × D)) : Part :=
  (forwardBody u).part.times

theorem forward {u : Net (A × H × P × B) (H × C × D)}
    (L : (x : X) → List (I x)) (a : X → A) (h : X → H)
    (p : (x : X) → I x → P) (b : (x : X) → I x → B)
    (c : (x : X) → I x → C) (d : (x : X) → I x → D)
    (step : (x : X) → H → I x → H)
    (hc : u.Rep (fun t : Σ x, H × I x => (a t.1, t.2.1, p t.1 t.2.2, b t.1 t.2.2))
      (fun t => (step t.1 t.2.1 t.2.2, c t.1 t.2.2, d t.1 t.2.2))) :
    Executes 1 (fun x => (L x).length)
      (fun x s => ⟨((L x).length : ℝ) :: (words (a x, h x) ++ (rows ((L x).map (p x)) ++ s)),
        rows ((L x).map (b x)), [], []⟩)
      (fun x s => ⟨words (a x, (L x).foldl (step x) (h x)) ++ s, [],
        rows (((L x).map (c x)).reverse), rows (((L x).map (d x)).reverse)⟩) u.forward := by
  have rule : (forwardBody u).Rep
      (fun t : ℝ × (Σ x, H × I x) =>
        ((t.1, a t.2.1, t.2.2.1, p t.2.1 t.2.2.2), b t.2.1 t.2.2.2, (), ()))
      (fun t => ((t.1, a t.2.1, step t.2.1 t.2.2.1 t.2.2.2), (),
        c t.2.1 t.2.2.2, d t.2.1 t.2.2.2)) := by
    have input := Net.Rep.refl (fun t : ℝ × (Σ x, H × I x) =>
      ((t.1, a t.2.1, t.2.2.1, p t.2.1 t.2.2.2), b t.2.1 t.2.2.2, (), ()))
    have data := input.fst.snd.snd
    have args := input.fst.snd.fst.pair (data.fst.pair (data.snd.pair input.snd.fst))
    have out := args.trans (hc.pull Prod.snd)
    have header := input.fst.fst.pair (input.fst.snd.fst.pair out.fst)
    exact header.pair (input.snd.snd.fst.pair out.snd)
  exact Driver.forward_loop L a h p b c d step _ (Net.Rep.ports_run rule)

private def rewindBody (H C D : Type) [Pack H] [Pack C] [Pack D] :
    Net ((ℝ × H) × Unit × C × D) ((ℝ × H × D) × C × Unit × Unit) :=
  let f := Net.refl ((ℝ × H) × Unit × C × D)
  let out := f.fst.fst.pair (f.fst.snd.pair f.snd.snd.snd)
  out.pair (f.snd.snd.fst.pair (f.snd.fst.pair f.snd.fst))

def rewindCode (H C D : Type) [Pack H] [Pack C] [Pack D] : Part :=
  (rewindBody H C D).part.times

/-- Restore both reversed streams in one counted pass, keeping the header
above the stream returned to the operand stack. -/
theorem rewind (L : (x : X) → List (I x)) (h : X → H) (c : (x : X) → I x → C)
    (d : (x : X) → I x → D) :
    Executes 1 (fun x => (L x).length)
      (fun x s => ⟨((L x).length : ℝ) :: (words (h x) ++ s), [],
        rows (((L x).map (c x)).reverse), rows (((L x).map (d x)).reverse)⟩)
      (fun x s => ⟨words (h x) ++ (rows ((L x).map (d x)) ++ s),
        rows ((L x).map (c x)), [], []⟩) (rewindCode H C D) := by
  have rule : (rewindBody H C D).Rep
      (fun z : ℝ × H × C × D => ((z.1, z.2.1), (), z.2.2.1, z.2.2.2))
      (fun z => ((z.1, z.2.1, z.2.2.2), z.2.2.1, (), ())) := by
    have f := Net.Rep.refl (fun z : ℝ × H × C × D => ((z.1, z.2.1), (), z.2.2.1, z.2.2.2))
    have out := f.fst.fst.pair (f.fst.snd.pair f.snd.snd.snd)
    exact out.pair (f.snd.snd.fst.pair (f.snd.fst.pair f.snd.fst))
  exact Driver.rewind_loop L h c d _ (Net.Rep.ports_run rule)

end Lumii.Driver.Build
