import Lumii.Driver.Solver
import Lumii.Driver.Build.CapMachine
import Lumii.Driver.Build.Interface
import Lumii.Driver.Build.Labels
import Lumii.Driver.Build.Levels
import Lumii.Driver.Build.PlaneBase

/-! Link the row adapter, placement search and label pass into one stack program. -/

open Lumii.PlaneCut.Ram Lumii.Reduction

namespace Lumii.Driver.Build

variable {B : Type} [Pack B]

def programUsing (M : Scan.Machine) (d : ℕ) (u : Net (Unit × B) (BallRow (d+2))) :
    Scan.Machine :=
  close (u.prepare.seq ((placementCode (planeCode M) (capCode M) d).part.seq (reportCode (d+2))))

-- Specializing on a concrete Pack would let the caller extract the planar ROM
-- as a closed initializer. Keep this call inside the generator.
set_option compiler.extract_closed false in
@[noinline, nospecialize] def generate (d : ℕ) (u : Net (Unit × B) (BallRow (d+2))) : Scan.Machine :=
  programUsing (Fast.generate ()) d u

theorem generate_spec {X : Type} {n : X → ℕ} (d : ℕ) (u : Net (Unit × B) (BallRow (d+2)))
    (b : (x : X) → Fin (n x) → B) (p : (x : X) → Fin (n x) → Vec (d+2))
    (r : (x : X) → Fin (n x) → ℝ) (s : (x : X) → Fin (n x) → Bool)
    (w : (x : X) → Fin (n x) → ℝ) (hw : ∀ x i, 0 ≤ w x i)
    (hc : u.Rep (fun t : Σ x, Fin (n x) => ((),b t.1 t.2))
      (fun t => ballRows p r s w t.1 t.2)) :
    ∃ C : ℕ, 0 < C ∧ ∀ x,
      let z := answer d (p x) (r x) (s x) (w x)
      RunsOn (generate d u) (start () (b x))
        (finish z.1 z.2 ((List.finRange (n x)).filter (hits (p x) (r x) (s x) z.1)))
        (C * (n x + 1)^(d+2)) (C * (n x + 1)) := by
  have he : generate d u = programUsing Fast.solver d u :=
    congrArg (fun M => programUsing M d u) Fast.generate_eq
  rw [he]
  let z x := answer d (p x) (r x) (s x) (w x)
  let V := tape (order n) (ballRows p r s w)
  have pre := Build.prepare (a := blank X) (b := b) (c := ballRows p r s w) hc
  have hp : PlaneRep (planeCode Fast.solver) := @Build.plane
  have hc' : CapRep (capCode Fast.solver) := @Build.capMachine
  have main := Build.placementMachine hp hc' (order n) (order_all n) d p r s w hw
  have body : Executes (d+2) n (layout (blank X) V) (layout z V)
      (placementCode (planeCode Fast.solver) (capCode Fast.solver) d).part :=
    main.executes.congr (by simp [len,order]) (fun _ _ => rfl) (fun _ _ => rfl)
  have last := Build.report p r s w z
  exact Build.external (a := blank X) (b := b) (z := z)
    (f := fun x => hits (p x) (r x) (s x) (z x).1)
    ((pre.weaken (by omega)).seq (body.seq (last.weaken (by omega))))

end Lumii.Driver.Build
