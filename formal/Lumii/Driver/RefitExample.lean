import Lumii.Driver.RefitGeometry
import Lumii.Driver.RefitLoss

/-! Sharp examples for maximum-clique refitting. The first five votes omit
one tetrahedral vertex, so the core and the diagonal triangle tie. With all
six votes only the core is maximum, and every refit loses one hit. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus.RefitExample
noncomputable section

def votes (n : ℕ) (i : Fin n) : Space := point i.val

local instance : DecidablePred core := fun i => by unfold core; infer_instance

def C (n : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => core i.val

def T (n : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => i.val < 3

variable {n : ℕ} {D : Finset (Fin n)} {x : Space}

theorem cards (hn : n = 5 ∨ n = 6) :
    (C n).card = n - 2 ∧ (T n).card = 3 ∧ (T n ∩ C n).card = 1 := by
  rcases hn with rfl | rfl <;> decide

theorem clique_C (hn : n = 5 ∨ n = 6) : Clique (overlap (votes n) radius) (C n) := by
  intro i hi j hj hij
  exact ⟨hij, (near_iff i.val j.val (by omega) (by omega)).mpr
    (.inl ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩)⟩

theorem clique_T (hn : n = 5 ∨ n = 6) : Clique (overlap (votes n) radius) (T n) := by
  intro i hi j hj hij
  exact ⟨hij, (near_iff i.val j.val (by omega) (by omega)).mpr
    (.inr ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩)⟩

theorem clique_subset (hn : n = 5 ∨ n = 6) (hD : Clique (overlap (votes n) radius) D) :
    D ⊆ C n ∨ D ⊆ T n := by
  by_cases h : D ⊆ C n
  · exact .inl h
  obtain ⟨i, hi, hnot⟩ := Finset.not_subset.mp h
  have hnc : ¬core i.val := fun hc => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
  right
  intro j hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_cases hij : i = j
  · subst j
    unfold core at hnc
    omega
  have hnear := (near_iff i.val j.val (by omega) (by omega)).mp (hD i hi j hj hij).2
  exact (hnear.resolve_left (fun h => hnc h.1)).2

theorem maxClique_iff (hn : n = 5 ∨ n = 6) (D : Finset (Fin n)) :
    MaxClique (votes n) radius D ↔ D = C n ∨ n = 5 ∧ D = T n := by
  obtain ⟨hc, ht, _⟩ := cards hn
  constructor
  · intro hD
    have hsize := hD.2 _ (clique_C hn)
    rcases clique_subset hn hD.1 with h | h
    · exact .inl (Finset.eq_of_subset_of_card_le h hsize)
    · have hle := Finset.card_le_card h
      exact .inr ⟨by omega, Finset.eq_of_subset_of_card_le h (by omega)⟩
  · intro hD
    have hsize : D.card = n - 2 := by
      rcases hD with rfl | ⟨_, rfl⟩ <;> omega
    constructor
    · rcases hD with rfl | ⟨_, rfl⟩
      · exact clique_C hn
      · exact clique_T hn
    · intro E hE
      rcases clique_subset hn hE with h | h <;> have := Finset.card_le_card h <;> omega

theorem core_bound (hn : n = 5 ∨ n = 6) (x : Space) :
    (hits (votes n) radius x ∩ C n).card ≤ 2 := by
  by_contra! h
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp h
  obtain ⟨di, ci⟩ := Finset.mem_inter.mp hi
  obtain ⟨dj, cj⟩ := Finset.mem_inter.mp hj
  obtain ⟨dk, ck⟩ := Finset.mem_inter.mp hk
  exact no_face i.val j.val k.val (by omega) (by omega) (by omega)
    (Finset.mem_filter.mp ci).2 (Finset.mem_filter.mp cj).2 (Finset.mem_filter.mp ck).2
    (mt Fin.ext hij) (mt Fin.ext hik) (mt Fin.ext hjk) x
    (Finset.mem_filter.mp di).2 (Finset.mem_filter.mp dj).2 (Finset.mem_filter.mp dk).2

/-- Every fit of at least three votes covers exactly the diagonal triangle. -/
theorem hits_eq_T (hn : n = 5 ∨ n = 6) (h : 3 ≤ (hits (votes n) radius x).card) :
    hits (votes n) radius x = T n := by
  rcases clique_subset hn (hits_clique _ _ x) with hc | ht
  · have hb := core_bound hn x
    rw [Finset.inter_eq_left.mpr hc] at hb
    omega
  · exact Finset.eq_of_subset_of_card_le ht ((cards hn).2.1.le.trans h)

theorem hub_optimal (hn : n = 5 ∨ n = 6) :
    Deepest (votes n) radius hub ∧ hits (votes n) radius hub = T n ∧
      (hits (votes n) radius hub).card = 3 := by
  have hsub : T n ⊆ hits (votes n) radius hub := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hub_hits i.val (Finset.mem_filter.mp hi).2⟩
  have ht := (cards hn).2.1
  have heq := hits_eq_T hn (ht.ge.trans (Finset.card_le_card hsub))
  refine ⟨?_, heq, by rw [heq, ht]⟩
  intro y
  rw [heq, ht]
  by_contra! h
  rw [hits_eq_T hn h.le, ht] at h
  exact h.false

theorem refit_C (hn : n = 5 ∨ n = 6) (hx : IsRefit (votes n) radius (C n) x) :
    hits (votes n) radius x ⊆ C n ∧ (hits (votes n) radius x).card = 2 ∧
      (hits (votes n) radius x).card < (hits (votes n) radius hub).card := by
  obtain ⟨hc, _, hi⟩ := cards hn
  have hp := hx.pair (clique_C hn) (by omega)
  rcases clique_subset hn (hits_clique _ _ x) with h | h
  · have heq := le_antisymm (core_bound hn x) hp
    rw [Finset.inter_eq_left.mpr h] at heq
    exact ⟨h, heq, by rw [heq, (hub_optimal hn).2.2]; decide⟩
  · have hle := Finset.card_le_card (Finset.inter_subset_inter_right (u := C n) h)
    omega

theorem refit_T (hn : n = 5 ∨ n = 6) :
    IsRefit (votes n) radius (T n) hub ∧
      ∀ x, IsRefit (votes n) radius (T n) x → hits (votes n) radius x = T n := by
  obtain ⟨hbest, heq, hsize⟩ := hub_optimal hn
  have hfit : IsRefit (votes n) radius (T n) hub := by
    intro y
    unfold refitScore
    apply Nat.add_le_add _ (hbest y)
    rw [heq, Finset.inter_self]
    exact Nat.mul_le_mul_left _ (Finset.card_le_card Finset.inter_subset_right)
  refine ⟨hfit, fun x hx => ?_⟩
  have h := (refitScore_eq_iff.mp (le_antisymm (hfit x) (hx hub))).2
  exact hits_eq_T hn (hsize.ge.trans h.ge)

/-- At five votes the two maximum cliques have refit counts two and three. -/
theorem five_votes :
    (C 5).card = 3 ∧ (T 5).card = 3 ∧ (T 5 ∩ C 5).card = 1 ∧ C 5 ≠ T 5 ∧
    (∀ D, MaxClique (votes 5) radius D ↔ D = C 5 ∨ D = T 5) ∧
    Deepest (votes 5) radius hub ∧ hits (votes 5) radius hub = T 5 ∧
    (hits (votes 5) radius hub).card = 3 ∧
    (∃ x, IsRefit (votes 5) radius (C 5) x) ∧
    (∀ x, IsRefit (votes 5) radius (C 5) x →
      hits (votes 5) radius x ⊆ C 5 ∧ (hits (votes 5) radius x).card = 2 ∧
      (hits (votes 5) radius x).card < (hits (votes 5) radius hub).card) ∧
    IsRefit (votes 5) radius (T 5) hub ∧
    ∀ x, IsRefit (votes 5) radius (T 5) x → hits (votes 5) radius x = T 5 := by
  have hn : 5 = 5 ∨ 5 = 6 := .inl rfl
  obtain ⟨hc, ht, hi⟩ := cards hn
  obtain ⟨hbest, heq, hsize⟩ := hub_optimal hn
  refine ⟨hc, ht, hi, by decide, ?_, hbest, heq, hsize, refit_exists _ _ _,
    fun _ hx => refit_C hn hx, refit_T hn⟩
  intro D
  simpa using maxClique_iff hn D

/-- At six votes every refit of the unique maximum clique loses. -/
theorem six_votes :
    (C 6).card = 4 ∧ (T 6).card = 3 ∧ (T 6 ∩ C 6).card = 1 ∧
    (∀ D, MaxClique (votes 6) radius D ↔ D = C 6) ∧
    Deepest (votes 6) radius hub ∧ hits (votes 6) radius hub = T 6 ∧
    (hits (votes 6) radius hub).card = 3 ∧
    (∃ x, IsRefit (votes 6) radius (C 6) x) ∧
    ∀ D, MaxClique (votes 6) radius D → ∀ x, IsRefit (votes 6) radius D x →
      hits (votes 6) radius x ⊆ D ∧ (hits (votes 6) radius x).card = 2 ∧
      (hits (votes 6) radius x).card < (hits (votes 6) radius hub).card := by
  have hn : 6 = 5 ∨ 6 = 6 := .inr rfl
  have hmax (D : Finset (Fin 6)) : MaxClique (votes 6) radius D ↔ D = C 6 := by
    simpa using maxClique_iff hn D
  obtain ⟨hc, ht, hi⟩ := cards hn
  obtain ⟨hbest, heq, hsize⟩ := hub_optimal hn
  refine ⟨hc, ht, hi, hmax, hbest, heq, hsize, refit_exists _ _ _, ?_⟩
  intro D hD x hx
  rw [(hmax D).mp hD] at hx ⊢
  exact refit_C hn hx

end
end Lumii.Driver.Consensus.RefitExample
