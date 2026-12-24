import Lumii.Driver.CountLink
import Lumii.Driver.PowerSaving
import Lumii.Driver.LogSaving
import Lumii.Driver.LocationTransfer

/-! Conditional exponent lower bound and logarithmic-saving transfers
composed from the fixed-overhead solver links. -/

open Lumii.Reduction Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver

theorem conditional_exponent (D : ℕ) (hd : 2 ≤ D)
    (hard : ¬ ∃ (M : Machine) (T S : ℕ → ℕ), DegeneracySolver D M T S ∧ Faster D T) :
    ¬ ∃ (P : Machine) (T S : ℕ → ℕ), CountSolver D P T S ∧ Faster D T := by
  rintro ⟨P, T, S, hp, ht⟩
  obtain ⟨E, A, C, _, hlink⟩ := decision_link hd
  exact hard ⟨close ((E.seq (call P)).seq A),
    fun n => T (n * 2) + C * (n + 1), fun n => S (n * 2) + C * (n + 1),
    hlink P T S hp, Faster.transfer hd ht C⟩

theorem count_log {D : ℕ} (hd : 2 ≤ D) {P : Machine} {T S : ℕ → ℕ}
    (hp : CountSolver D P T S) (ht : LogSaving D T) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧ LogSaving D (fun n => T (n * 2) + C * (n + 1)) ∧
      ∀ (n : ℕ) (p : Fin n → Fin D → ℤ), Function.Injective p →
        ∃ b : Bool, decision p b ∧
          RunsOn M (start () (points p)) (incidenceOutput p [] b)
            (T (n * 2) + C * (n + 1)) (S (n * 2) + C * (n + 1)) := by
  obtain ⟨E, A, C, hC, hlink⟩ := count_link hd
  exact ⟨close ((E.seq (call P)).seq A), C, hC, LogSaving.transfer hd ht C, hlink P T S hp⟩

theorem location_log {D : ℕ} (hd : 2 ≤ D) {P : Machine} {T S : ℕ → ℕ}
    (hp : LocationSolver D P T S) (ht : LogSaving D T) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧ LogSaving D (fun n => T (n * 2) + C * (n + 1)) ∧
      HyperplaneSolver D M (fun n => T (n * 2) + C * (n + 1))
        (fun n => S (n * 2) + C * (n + 1)) := by
  obtain ⟨E, A, C, hC, hlink⟩ := location_transfer hd
  exact ⟨close ((E.seq (call P)).seq A), C, hC, LogSaving.transfer hd ht C, hlink P T S hp⟩

end Lumii.Driver
