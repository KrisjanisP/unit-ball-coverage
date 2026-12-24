import Lumii.Localize.Filter
import Lumii.Localize.Peeling
import Lumii.Localize.Radius

/-! Five ways to choose label sets for local maximization at a common radius. -/

open Lumii.Driver.Consensus Lumii.SphereChart Lumii.ScoreBound
namespace Lumii.Localize
noncomputable section

inductive Method | whole | all | large | union | core

variable {n : ℕ}

def jobs (a : Method) (v : Fin n → Space) (r : ℝ) (c : ℕ) : Finset (Finset (Fin n)) :=
  match a with
  | .whole => singleJob Finset.univ
  | .all => allLeaves (scaled v r) (List.finRange n)
  | .large => largeLeaves (scaled v r) (List.finRange n) c
  | .union => singleJob ((largeLeaves (scaled v r) (List.finRange n) c).biUnion id)
  | .core => singleJob (core (overlap v r) c)

theorem scaled_hits (v : Fin n → Space) {r : ℝ} (hr : 0 < r) (t : Space) :
    captured (scaled v r) (r⁻¹ • t) = hits v r t := by
  ext i
  rw [mem_captured, hits, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  exact scaled_dist hr t (v i)

-- The generic filtering lemmas use classical equality on the label type.
private theorem label_eq (n : ℕ) :
    instDecidableEqFin n = (fun i j : Fin n => Classical.propDecidable (i = j)) :=
  Subsingleton.elim _ _

theorem jobs_retain (a : Method) (v : Fin n → Space) {r : ℝ} (hr : 0 < r) (c : ℕ) :
    retains (hits v r) c (jobs a v r c) := by
  have transfer {U : Finset (Finset (Fin n))} (h : retains (captured (scaled v r)) c U) :
      retains (hits v r) c U := by
    intro t ht
    rw [← scaled_hits v hr t] at ht ⊢
    exact h _ ht
  cases a with
  | whole => exact singleJob_retains _ _ _ (fun _ _ => Finset.subset_univ _)
  | all => exact transfer (all_retains _ _ c List.mem_finRange)
  | large => exact transfer (large_retains _ _ c List.mem_finRange)
  | union =>
    rw [jobs, label_eq n]
    exact transfer (union_retains _ _ c List.mem_finRange)
  | core => exact singleJob_retains _ _ _ (fun t => core_hits v r t c)

theorem jobs_optimal (a : Method) (v : Fin n → Space) {r : ℝ} (hr : 0 < r)
    (y : Space) (z : Finset (Fin n) → Space)
    (hz : ∀ S ∈ jobs a v r (hits v r y).card, ∀ t,
      (hits v r t ∩ S).card ≤ (hits v r (z S) ∩ S).card)
    {x : Space} {m : ℕ} (h : Selected (hits v r) y (jobs a v r (hits v r y).card) z x m) :
    m = (hits v r x).card ∧ (∀ t, (hits v r t).card ≤ m) ∧ (m = (hits v r y).card → x = y) := by
  rw [label_eq n] at hz
  exact filtered_maximum (hits v r) y _ (jobs_retain a v hr _) z hz h

/-- Every local score is attained among the finitely many realized hit sets.
The seed makes this range nonempty even with no labels or no jobs. -/
theorem jobs_attained (a : Method) (v : Fin n → Space) {r : ℝ} (hr : 0 < r) (y : Space) :
    ∃ z x m, (∀ S ∈ jobs a v r (hits v r y).card, ∀ t,
      (hits v r t ∩ S).card ≤ (hits v r (z S) ∩ S).card) ∧
      Selected (hits v r) y (jobs a v r (hits v r y).card) z x m ∧
      m = (hits v r x).card ∧ (∀ t, (hits v r t).card ≤ m) ∧ (m = (hits v r y).card → x = y) := by
  have localMax (S : Finset (Fin n)) : ∃ w, ∀ t,
      (hits v r t ∩ S).card ≤ (hits v r w ∩ S).card := by
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Set.exists_max_image (Set.range (hits v r))
      (fun T => (T ∩ S).card) (Set.toFinite _) ⟨_, Set.mem_range_self y⟩
    exact ⟨w, fun t => hw _ (Set.mem_range_self t)⟩
  choose z hz using localMax
  obtain ⟨x, m, h⟩ := exists_selection (hits v r) y (jobs a v r (hits v r y).card) z
  exact ⟨z, x, m, fun S _ => hz S, h, jobs_optimal a v hr y z (fun S _ => hz S) h⟩

end
end Lumii.Localize
