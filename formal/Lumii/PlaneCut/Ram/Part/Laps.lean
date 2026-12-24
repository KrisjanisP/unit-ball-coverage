import Lumii.PlaneCut.Ram.Part.Loop

/-!
Group arbitrarily many returns to a loop head into a single induction
step. A continuation starts at that same head. Its time is added once
and its width competes with the peak of the preceding laps.
-/

namespace Lumii.PlaneCut.Ram.Part
noncomputable section
open Rewrite

def Laps (p : Part) (x y : Stacks) (t b : ℕ) :=
  ∀ ⦃u : Stacks⦄ ⦃v c : ℕ⦄, p.Runs y u v c → p.Runs x u (t+v) (max b c)

variable {p : Part} {x y z s : Stacks} {t b v c : ℕ}

theorem Laps.mono (h : p.Laps x y t b) (ht : t ≤ v) (hb : b ≤ c) :
    p.Laps x y v c := by
  intro u w d hw
  exact (h hw).mono (by omega) (by omega)

theorem Laps.join (h : p.Laps x y t b) (g : p.Laps y z v c) :
    p.Laps x z (t+v) (max b c) := by
  intro u w d hw
  exact (h (g hw)).mono (by omega) (by omega)

theorem lap {g : Rule Bool} (hx : g.matchesInput x) (he : g.eval x = (true,y))
    (body : p.Runs (y.join s) z t b) :
    (loop g p).Laps (x.join s) z (g.size+t) (max (20+(x.join s).size+g.size) b) := by
  intro u w d hw
  exact (next hx he body hw).mono le_rfl (by omega)

end
end Lumii.PlaneCut.Ram.Part
