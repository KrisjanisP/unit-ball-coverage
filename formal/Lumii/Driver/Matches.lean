import Lumii.Driver.MomentCurve
import Lumii.Driver.VoteScale
import Lumii.Driver.Unit

/-! Prescribed pairs, identity rotation and unit tolerance. The promise
applies to each list separately. Votes may coincide and the two lists
may share coordinates. -/

open Lumii.SphereChart Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver.Consensus
noncomputable section
open scoped Classical

variable {n : ℕ}

def Cloud (p : Fin n → Space) : Prop :=
  Function.Injective p ∧ (∀ i j, ∃ t : ℚ, p i j = (t:ℝ)) ∧
    ∀ i : Fin 4 → Fin n, Function.Injective i → (differences p i).det ≠ 0

def matched (p q : Fin n → Space) (t : Space) :=
  (List.finRange n).filter fun i => decide (‖p i + t - q i‖ ≤ 1)

def MatchCount (P : Machine) (T S : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (p q : Fin n → Space), Cloud p → Cloud q →
    ∃ t : Space, (∀ y, (matched p q y).length ≤ (matched p q t).length) ∧
      RunsOn P (start () (fun i => (p i,q i)))
        ⟨[((matched p q t).length:ℝ)],[],[],[]⟩ (T n) (S n)

theorem matched_votes (p q : Fin n → Space) (t : Space) :
    matched p q t = covered (fun i => q i - p i) t := by
  unfold matched covered
  congr 1
  funext i
  simp only [dist_eq_norm, show t - (q i - p i) = p i + t - q i by abel]

def source (v : Fin n → Space) := curve n (spacing v)
def target (v : Fin n → Space) (i : Fin n) := source v i + v i

theorem realize_votes (v : Fin n → Space) (t : Space) :
    matched (source v) (target v) t = covered v t := by
  simp [matched_votes, target]

end
end Lumii.Driver.Consensus
