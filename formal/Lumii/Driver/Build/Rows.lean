import Lumii.Driver.Build.Ball
import Lumii.Driver.Build.Passes
import Lumii.Driver.Rows

/-! Compile direct cap and closed-ball scoring at a fixed point. -/

open Lumii.Reduction
open scoped Classical InnerProductSpace

namespace Lumii.Driver.Build

variable {X A : Type} [Pack A] {I : X → Type} {d : ℕ}

def Net.probeCaps (z : Net A (Vec d)) : Cmd A (Vec d × ℝ) :=
  let i := Net.refl (A × CapRow d)
  let j := i.fst.trans z
  probeCode z (i.snd.snd.fst.le (i.snd.fst.inner j)) i.snd.snd.snd

def Net.probeBalls (z : Net A (Vec d)) : Cmd A (Vec d × ℝ) :=
  let i := Net.refl (A × BallRow d)
  let j := i.fst.trans z
  probeCode z (i.snd.fst.ballHit i.snd.snd.fst i.snd.snd.snd.fst j) i.snd.snd.snd.snd

variable [∀ x, Fintype (I x)]

theorem probeCaps {Z : Net A (Vec d)} (L : (x : X) → List (I x)) (hL : Enumerates L)
    (u : (x : X) → I x → Vec d) (b w : (x : X) → I x → ℝ)
    {a : X → A} {z : X → Vec d} (hz : Z.Rep a z) :
    Z.probeCaps.Rep 1 a (tape L (capRows u b w))
      (fun x => (z x,caps (u x) (b x) (w x) (z x))) := by
  have i := Net.Rep.refl (fun t : Σ x, I x => (a t.1,capRows u b w t.1 t.2))
  have j := i.fst.trans (hz.pull Sigma.fst)
  exact Build.probe L hL z (fun x l => b x l ≤ ⟪u x l,z x⟫_ℝ) w hz
    (i.snd.snd.fst.le (i.snd.fst.inner j)) i.snd.snd.snd

theorem probeBalls {Z : Net A (Vec d)} (L : (x : X) → List (I x)) (hL : Enumerates L)
    (p : (x : X) → I x → Vec d) (r : (x : X) → I x → ℝ)
    (s : (x : X) → I x → Bool) (w : (x : X) → I x → ℝ)
    {a : X → A} {z : X → Vec d} (hz : Z.Rep a z) :
    Z.probeBalls.Rep 1 a (tape L (ballRows p r s w))
      (fun x => (z x,balls (p x) (r x) (s x) (w x) (z x))) := by
  have i := Net.Rep.refl (fun t : Σ x, I x => (a t.1,ballRows p r s w t.1 t.2))
  have j := i.fst.trans (hz.pull Sigma.fst)
  exact Build.probe L hL z (fun x l => ballHit (p x l) (r x l) (s x l) (z x)) w hz
    (i.snd.fst.ballHit i.snd.snd.fst i.snd.snd.snd.fst j) i.snd.snd.snd.snd

end Lumii.Driver.Build
