import Lumii.Driver.Matches

/-! A partial matching may omit points on either side. Each list has
its own order, and any source may be matched with any target. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus
noncomputable section
open scoped Classical

variable {n : ℕ}

def Separated (p : Fin n → Space) : Prop :=
  ∀ i j, i ≠ j → 2 < dist (p i) (p j)

def shifts (p q : Fin n → Space) (e : Fin n × Fin n) : Space :=
  q e.2 - p e.1

def contacts (p q : Fin n → Space) (t : Space) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => dist t (shifts p q e) ≤ 1

def MatchingAt (p q : Fin n → Space) (t : Space) (J : Finset (Fin n × Fin n)) : Prop :=
  Set.InjOn Prod.fst (J : Set (Fin n × Fin n)) ∧ Set.InjOn Prod.snd (J : Set (Fin n × Fin n)) ∧
    ∀ e ∈ J, ‖p e.1 + t - q e.2‖ ≤ 1

def MatchingOpt (p q : Fin n → Space) (k : ℕ) : Prop :=
  (∃ t J, MatchingAt p q t J ∧ J.card = k) ∧
  ∀ t J, MatchingAt p q t J → J.card ≤ k

theorem mem_contacts (p q : Fin n → Space) (t : Space) (e : Fin n × Fin n) :
    e ∈ contacts p q t ↔ ‖p e.1 + t - q e.2‖ ≤ 1 := by
  simp [contacts, shifts, dist_eq_norm, show t - (q e.2 - p e.1) = p e.1 + t - q e.2 by abel]

theorem MatchingAt.subset {p q : Fin n → Space} {t : Space} {J : Finset (Fin n × Fin n)}
    (h : MatchingAt p q t J) : J ⊆ contacts p q t :=
  fun e he => (mem_contacts p q t e).mpr (h.2.2 _ he)

theorem contacts_close {p q : Fin n → Space} {t : Space} {e f : Fin n × Fin n}
    (he : e ∈ contacts p q t) (hf : f ∈ contacts p q t) :
    dist (shifts p q e) (shifts p q f) ≤ 2 := by
  have h := (Finset.mem_filter.mp he).2
  have g := (Finset.mem_filter.mp hf).2
  rw [dist_comm] at h
  linarith only [h, g, dist_triangle (shifts p q e) t (shifts p q f)]

theorem contacts_matching {p q : Fin n → Space} (hp : Separated p) (hq : Separated q)
    (t : Space) : MatchingAt p q t (contacts p q t) := by
  refine ⟨?_, ?_, fun e he => (mem_contacts p q t e).mp he⟩
  · intro e he f hf h
    have hle := contacts_close he hf
    apply Prod.ext h
    by_contra hne
    simp only [shifts, h, dist_sub_right] at hle
    exact (hq _ _ hne).not_ge hle
  · intro e he f hf h
    have hle := contacts_close he hf
    refine Prod.ext ?_ h
    by_contra hne
    simp only [shifts, h, dist_sub_left] at hle
    exact (hp _ _ hne).not_ge hle

theorem contacts_opt {p q : Fin n → Space} (hp : Separated p) (hq : Separated q)
    {t : Space} (h : ∀ y, (contacts p q y).card ≤ (contacts p q t).card) :
    MatchingOpt p q (contacts p q t).card :=
  ⟨⟨t, _, contacts_matching hp hq t, rfl⟩,
   fun y _ hy => (Finset.card_le_card hy.subset).trans (h y)⟩

theorem MatchingOpt.unique {p q : Fin n → Space} {k l : ℕ}
    (hk : MatchingOpt p q k) (hl : MatchingOpt p q l) : k = l := by
  obtain ⟨⟨t, J, ht, rfl⟩, h⟩ := hk
  obtain ⟨⟨u, I, hu, rfl⟩, g⟩ := hl
  exact le_antisymm (g t J ht) (h u I hu)

/-- In particular, interleaving the two input lists in memory does not
give the two entries of a record any preferred status. -/
theorem contacts_reorder (p q : Fin n → Space) (σ τ : Equiv.Perm (Fin n)) (t : Space) :
    (contacts (p ∘ σ) (q ∘ τ) t).card = (contacts p q t).card := by
  apply Finset.card_equiv (Equiv.prodCongr σ τ)
  intro e
  simp [mem_contacts]

end
end Lumii.Driver.Consensus
