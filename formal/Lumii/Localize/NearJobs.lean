import Lumii.Localize.NearMenu
import Lumii.Localize.Jobs

/-!
Compare the seed and all job menu points by local count, then by distance
from the seed. Distinct points tied on both criteria remain winners.
-/

open Lumii.Driver.Consensus Lumii.SphereChart
namespace Lumii.Localize.Nearest
noncomputable section

variable {n : ℕ}

def candidates (a : Method) (p : Fin n → Space) (r : ℝ) (s : Space) : Set (Space × ℕ) :=
  insert (s, (hits p r s).card) (⋃ I ∈ jobs a p r (hits p r s).card,
    (fun x => (x, (hits p r x ∩ I).card)) '' menu p (fun _ => r) s I)

theorem candidates_finite (a : Method) (p : Fin n → Space) (r : ℝ) (s : Space) :
    (candidates a p r s).Finite := by
  apply Set.Finite.insert
  apply (jobs a p r (hits p r s).card).finite_toSet.biUnion
  intro I _
  exact (menu_finite p (fun _ => r) s I).image _

variable {a : Method} {p : Fin n → Space} {r : ℝ} {s x : Space} {c : ℕ}

theorem score_le_hits {q : Space × ℕ} (hq : q ∈ candidates a p r s) :
    q.2 ≤ (hits p r q.1).card := by
  rcases Set.mem_insert_iff.mp hq with rfl | h
  · exact le_rfl
  obtain ⟨I, _, y, _, rfl⟩ := Set.mem_iUnion₂.mp h
  exact Finset.card_le_card (Finset.inter_subset_left (s₁ := hits p r y) (s₂ := I))

private theorem mem_hits {i : Fin n} : i ∈ hits p r x ↔ dist x (p i) ≤ r := by
  rw [hits, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- Every comparison point is matched or improved on both criteria, with
strict distance improvement unless the very same point is reported. -/
theorem candidates_dominate (a : Method) (p : Fin n → Space) (hr : 0 < r) (s t : Space) :
    ∃ x c, (x, c) ∈ candidates a p r s ∧ (hits p r t).card ≤ c ∧
      dist s x ≤ dist s t ∧ (x ≠ t → dist s x < dist s t) := by
  rcases le_or_gt (hits p r t).card (hits p r s).card with h | h
  · refine ⟨s, _, Set.mem_insert _ _, h, ?_, ?_⟩
    · rw [dist_self]
      exact dist_nonneg
    · rw [dist_self]
      exact dist_pos.mpr
  obtain ⟨I, hI, hsub⟩ := jobs_retain a p hr _ t h
  have ht : t ∈ lens p (fun _ => r) (hits p r t) := fun _ hi => mem_hits.mp hi
  obtain ⟨x, hx, hc⟩ := menu_dominates (s := s) ht
  have hm : x ∈ menu p (fun _ => r) s I := by
    rcases hx with hs | ⟨J, hJ, hsup⟩
    · exact Or.inl hs
    · exact Or.inr ⟨J, hJ.trans hsub, hsup⟩
  have hlt : x ≠ t → dist s x < dist s t :=
    fun hne => lt_of_not_ge fun hle => hne (hc.2 t ht hle).symm
  refine ⟨x, (hits p r x ∩ I).card, ?_, ?_, ?_, hlt⟩
  · exact Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨I, hI, x, hm, rfl⟩)
  · exact Finset.card_le_card (Finset.subset_inter
      (fun i hi => mem_hits.mpr (hc.1 i hi)) hsub)
  · rcases eq_or_ne x t with rfl | hne
    · exact le_rfl
    · exact (hlt hne).le

def Winner (a : Method) (p : Fin n → Space) (r : ℝ) (s x : Space) (c : ℕ) : Prop :=
  (x, c) ∈ candidates a p r s ∧
    (∀ q ∈ candidates a p r s, q.2 ≤ c) ∧
    (∀ q ∈ candidates a p r s, q.2 = c → dist s x ≤ dist s q.1)

theorem exists_winner (a : Method) (p : Fin n → Space) (r : ℝ) (s : Space) :
    ∃ x c, Winner a p r s x c := by
  have hf := candidates_finite a p r s
  obtain ⟨q, hq, hmax⟩ := Set.exists_max_image _ Prod.snd hf ⟨_, Set.mem_insert _ _⟩
  obtain ⟨⟨x, c⟩, ⟨hx, he⟩, hmin⟩ := Set.exists_min_image _ (fun z => dist s z.1)
    (hf.sep fun z => z.2 = q.2) ⟨q, hq, rfl⟩
  exact ⟨x, c, hx, fun z hz => (hmax z hz).trans he.ge,
    fun z hz heq => hmin z ⟨hz, heq.trans he⟩⟩

/-- The strict part of domination prevents losing any nearest maximizer. -/
theorem nearest_mem_candidates (a : Method) (hr : 0 < r)
    (hmax : ∀ t, (hits p r t).card ≤ (hits p r x).card)
    (hnear : ∀ t, (hits p r t).card = (hits p r x).card → dist s x ≤ dist s t) :
    (x, (hits p r x).card) ∈ candidates a p r s := by
  obtain ⟨y, m, hy, hm, _, hlt⟩ := candidates_dominate a p hr s x
  have he := le_antisymm (hmax y) (hm.trans (score_le_hits hy))
  have hyx : y = x := by_contra fun hne => (hlt hne).not_ge (hnear y he)
  have hmx : m = (hits p r x).card := le_antisymm ((score_le_hits hy).trans (hmax y)) hm
  rwa [hyx, hmx] at hy

theorem winner_iff (hr : 0 < r) :
    Winner a p r s x c ↔
      c = (hits p r x).card ∧ (∀ t, (hits p r t).card ≤ c) ∧
      (∀ t, (hits p r t).card = c → dist s x ≤ dist s t) := by
  constructor
  · rintro ⟨hx, hmax, hnear⟩
    have hglobal (t : Space) : (hits p r t).card ≤ c := by
      obtain ⟨y, m, hy, hm, _⟩ := candidates_dominate a p hr s t
      exact hm.trans (hmax _ hy)
    refine ⟨le_antisymm (score_le_hits hx) (hglobal x), hglobal, ?_⟩
    intro t ht
    obtain ⟨y, m, hy, hm, hd, _⟩ := candidates_dominate a p hr s t
    exact (hnear _ hy (le_antisymm (hmax _ hy) (ht.ge.trans hm))).trans hd
  · rintro ⟨rfl, hmax, hnear⟩
    refine ⟨nearest_mem_candidates a hr hmax hnear, fun q hq =>
      (score_le_hits hq).trans (hmax q.1), ?_⟩
    intro q hq he
    exact hnear q.1 (le_antisymm (hmax q.1) (he.ge.trans (score_le_hits hq)))

end
end Lumii.Localize.Nearest
