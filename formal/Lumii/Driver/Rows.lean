import Lumii.Driver.Ball
import Lumii.Driver.Passes

/-! Record formats and direct scoring at a fixed point. -/

open Lumii.Reduction
open scoped Classical InnerProductSpace

namespace Lumii.Driver
noncomputable section
variable {X A : Type} [Pack A] {I : X → Type} {d : ℕ}

abbrev CapRow (k : ℕ) := Vec k × ℝ × ℝ
abbrev BallRow (k : ℕ) := Vec k × ℝ × Bool × ℝ

def capRows (u : (x : X) → I x → Vec d) (b w : (x : X) → I x → ℝ)
    (x : X) (i : I x) : CapRow d := (u x i,b x i,w x i)

def ballRows (p : (x : X) → I x → Vec d) (r : (x : X) → I x → ℝ)
    (s : (x : X) → I x → Bool) (w : (x : X) → I x → ℝ)
    (x : X) (i : I x) : BallRow d := (p x i,r x i,s x i,w x i)

variable [∀ x, Fintype (I x)]

theorem probeCaps (L : (x : X) → List (I x)) (hL : Enumerates L)
    (u : (x : X) → I x → Vec d) (b w : (x : X) → I x → ℝ)
    {a : X → A} {z : X → Vec d} (hz : Circuit a z) :
    Computes 1 a (tape L (capRows u b w))
      (fun x => (z x,caps (u x) (b x) (w x) (z x))) := by
  have i := Circuit.refl (fun t : Σ x, I x => (a t.1,capRows u b w t.1 t.2))
  have j := i.fst.trans (hz.pull Sigma.fst)
  exact probe L hL z (fun x l => b x l ≤ ⟪u x l,z x⟫_ℝ) w hz
    (i.snd.snd.fst.le (i.snd.fst.inner j)) i.snd.snd.snd

theorem probeBalls (L : (x : X) → List (I x)) (hL : Enumerates L)
    (p : (x : X) → I x → Vec d) (r : (x : X) → I x → ℝ)
    (s : (x : X) → I x → Bool) (w : (x : X) → I x → ℝ)
    {a : X → A} {z : X → Vec d} (hz : Circuit a z) :
    Computes 1 a (tape L (ballRows p r s w))
      (fun x => (z x,balls (p x) (r x) (s x) (w x) (z x))) := by
  have i := Circuit.refl (fun t : Σ x, I x => (a t.1,ballRows p r s w t.1 t.2))
  have j := i.fst.trans (hz.pull Sigma.fst)
  exact probe L hL z (fun x l => ballHit (p x l) (r x l) (s x l) (z x)) w hz
    (i.snd.fst.ballHit i.snd.snd.fst i.snd.snd.snd.fst j) i.snd.snd.snd.snd

end
end Lumii.Driver
