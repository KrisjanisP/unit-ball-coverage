import Lumii.Driver.Location
import Lumii.Driver.LocationLink
import Lumii.Driver.OptimalPlane
import Lumii.Driver.RecoverPlane
import Lumii.Driver.ReportPlane

/-! One call to a centre-only solver, with fixed encoding and decoding
blocks independent of the solver and its time and space functions. -/

open Lumii.Reduction Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.Lens.Elimination

namespace Lumii.Driver

theorem seq_assoc (a b c : Part) : (a.seq b).seq c = a.seq (b.seq c) := by
  have ext : ∀ {p q : Part}, p.size = q.size → p.code = q.code → p = q := by
    intro ⟨s₁, c₁, _⟩ ⟨s₂, c₂, _⟩ hs hc
    dsimp only at hs hc
    subst hs
    subst hc
    rfl
  refine ext (Nat.add_assoc _ _ _) ?_
  funext x y
  simp only [Part.seq, Nat.add_assoc, List.append_assoc]

theorem location_transfer {D : ℕ} (hd : 2 ≤ D) :
    ∃ (E A : Part) (C : ℕ), 0 < C ∧
      ∀ (P : Machine) (T S : ℕ → ℕ), LocationSolver D P T S →
        HyperplaneSolver D (close ((E.seq (call P)).seq A))
          (fun n => T (n*2)+C*(n+1)) (fun n => S (n*2)+C*(n+1)) := by
  obtain ⟨E, R, c, hc, hlink⟩ := location_link hd
  obtain ⟨H, d, hrec⟩ := recover_plane hd
  obtain ⟨B, e, hrep⟩ := report_plane D
  obtain ⟨_, _, _, hred⟩ := linear_reduction hd
  refine ⟨E, R.seq (H.seq B), c + d + e, by omega, fun P T S hP n p hin => ?_⟩
  obtain ⟨_, hinj, hrat, _, _, _⟩ := hred n p hin
  obtain ⟨x, hopt, hrun⟩ := hP (n * 2) (encoded hd p) hinj hrat
  let J := Lens.doubles (Lens.targets hd (Lens.height p) p) x
  obtain ⟨hj, hcJ⟩ := double_spec hd p hin x hopt
  let u := solve (points p) (fun i => decide (i ∈ J))
  obtain ⟨hu, hinc, hdec⟩ := optimal_plane hd p J hj hcJ
  refine ⟨u, decide (D + 1 ≤ (incident p u).card), hu, by rw [hinc, hj], hdec, ?_⟩
  have r₁ := hlink n p x P (T (n * 2)) (S (n * 2)) hrun
  have r₂ := hrec n p x
  have r₃ := hrep n p u
  have h := Part.Runs.join r₁ (Part.Runs.join r₂ r₃)
  rw [seq_assoc (E.seq (call P)) R (H.seq B)] at h
  refine close_run (h.mono ?_ ?_) <;> simp only [Nat.add_mul] <;> omega

end Lumii.Driver
