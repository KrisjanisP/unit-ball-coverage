import Lumii.Localize.NearJobs
import Lumii.Localize.QuotaScan

/-!
The job candidates retain every nearest point meeting a quota. Any list
enumerating the candidates therefore gives a correct quota profile.
-/

open Lumii.Driver.Consensus Lumii.SphereChart
namespace Lumii.Localize.Nearest

variable {n : ℕ} {p : Fin n → Space} {r : ℝ} {s x : Space} {q : ℕ}

theorem nearest_quota_mem (a : Method) (hr : 0 < r)
    (hx : q ≤ (hits p r x).card)
    (hnear : ∀ t, q ≤ (hits p r t).card → dist s x ≤ dist s t) :
    (x, (hits p r x).card) ∈ candidates a p r s := by
  obtain ⟨y, m, hy, hm, _, hlt⟩ := candidates_dominate a p hr s x
  have hu : m ≤ (hits p r y).card := score_le_hits hy
  have hyx : y = x := by_contra fun hne => (hlt hne).not_ge (hnear y (hx.trans (hm.trans hu)))
  subst y
  rwa [le_antisymm hu hm] at hy

variable {L : List (Space × ℕ)}

theorem job_dominates (a : Method) (hr : 0 < r)
    (hL : ∀ u, u ∈ L ↔ u ∈ candidates a p r s) :
    Profile.Dominates (fun x => (hits p r x).card) (fun x => dist s x ^ 2) L := by
  refine ⟨fun u hu => score_le_hits ((hL u).mp hu), ?_⟩
  intro t
  obtain ⟨y, m, hy, hm, hd, _⟩ := candidates_dominate a p hr s t
  exact ⟨(y, m), (hL _).mpr hy, hm, pow_le_pow_left₀ dist_nonneg hd 2⟩

theorem job_answers (a : Method) (hr : 0 < r)
    (hL : ∀ u, u ∈ L ↔ u ∈ candidates a p r s) (q : ℕ) :
    match (Profile.answers (fun x => dist s x ^ 2) L n)[q]?.getD none with
    | none => ∀ x, (hits p r x).card < q
    | some u => u ∈ L ∧ u.2 = (hits p r u.1).card ∧ q ≤ u.2 ∧
        ∀ x, q ≤ (hits p r x).card → dist s u.1 ^ 2 ≤ dist s x ^ 2 ∧
          (dist s x ^ 2 = dist s u.1 ^ 2 → (hits p r x).card ≤ u.2) := by
  have hb (x : Space) : (hits p r x).card ≤ n := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (hits p r x)
  have hs := Profile.answers_spec (job_dominates a hr hL) hb q
  cases h : (Profile.answers (fun x => dist s x ^ 2) L n)[q]?.getD none <;>
    simpa only [h] using hs

end Lumii.Localize.Nearest
