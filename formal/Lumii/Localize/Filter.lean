import Lumii.Localize.Leaves

/-!
Only strict improvements on the seed need a job that sees all their hits.
Compare the jobs using their local counts, keeping the seed on ties.
-/

open Lumii.ScoreBound
namespace Lumii.Localize
noncomputable section
open scoped Classical

variable {I X : Type}

def retains (g : X → Finset I) (c : ℕ) (U : Finset (Finset I)) : Prop :=
  ∀ x, c < (g x).card → ∃ S ∈ U, g x ⊆ S

/-- An empty label set needs no call. -/
def singleJob (S : Finset I) : Finset (Finset I) :=
  ({S} : Finset (Finset I)).filter (· ≠ ∅)

theorem singleJob_retains (g : X → Finset I) (c : ℕ) (S : Finset I)
    (h : ∀ x, c < (g x).card → g x ⊆ S) : retains g c (singleJob S) := by
  intro x hx
  have hs := h x hx
  have hn : S.Nonempty := Finset.card_pos.mp
    ((Nat.zero_le c).trans_lt (hx.trans_le (Finset.card_le_card hs)))
  exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hn.ne_empty⟩, hs⟩

/-- The report uses only the seed score and the scores inside individual jobs. -/
def Selected (g : X → Finset I) (y : X) (U : Finset (Finset I)) (z : Finset I → X)
    (x : X) (m : ℕ) : Prop :=
  (g y).card ≤ m ∧ (∀ S ∈ U, (g (z S) ∩ S).card ≤ m) ∧
    ((x = y ∧ m = (g y).card) ∨
      ∃ S ∈ U, x = z S ∧ m = (g (z S) ∩ S).card ∧ (g y).card < m)

theorem exists_selection (g : X → Finset I) (y : X) (U : Finset (Finset I))
    (z : Finset I → X) : ∃ x m, Selected g y U z x m := by
  let score (S : Finset I) := (g (z S) ∩ S).card
  by_cases h : ∀ S ∈ U, score S ≤ (g y).card
  · exact ⟨y, (g y).card, le_rfl, h, Or.inl ⟨rfl, rfl⟩⟩
  push Not at h
  obtain ⟨T, hT, ht⟩ := h
  obtain ⟨S, hS, hmax⟩ := U.exists_max_image score ⟨T, hT⟩
  have hs := ht.trans_le (hmax T hT)
  exact ⟨z S, score S, hs.le, hmax, Or.inr ⟨S, hS, rfl, rfl, hs⟩⟩

theorem filtered_maximum (g : X → Finset I) (y : X) (U : Finset (Finset I))
    (hr : retains g (g y).card U) (z : Finset I → X)
    (hz : ∀ S ∈ U, ∀ x, (g x ∩ S).card ≤ (g (z S) ∩ S).card)
    {x : X} {m : ℕ} (h : Selected g y U z x m) :
    m = (g x).card ∧ (∀ x', (g x').card ≤ m) ∧ (m = (g y).card → x = y) := by
  obtain ⟨hy, hu, hsource⟩ := h
  have hmax (a : X) : (g a).card ≤ m := by
    rcases le_or_gt (g a).card (g y).card with ha | ha
    · exact ha.trans hy
    obtain ⟨S, hS, hs⟩ := hr a ha
    have hlocal := hz S hS a
    rw [Finset.inter_eq_left.mpr hs] at hlocal
    exact hlocal.trans (hu S hS)
  refine ⟨le_antisymm ?_ (hmax x), hmax, ?_⟩
  · rcases hsource with ⟨rfl, rfl⟩ | ⟨S, _, rfl, rfl, _⟩
    · exact le_rfl
    · exact Finset.card_le_card Finset.inter_subset_left
  · intro he
    rcases hsource with ⟨hx, _⟩ | ⟨_, _, _, _, hlt⟩
    · exact hx
    · exact (hlt.ne he.symm).elim

variable {D : ℕ}

def allLeaves (p : I → Point D) (L : List I) : Finset (Finset I) :=
  (family p L).toFinset.image List.toFinset

def largeLeaves (p : I → Point D) (L : List I) (c : ℕ) : Finset (Finset I) :=
  (allLeaves p L).filter (c < ·.card)

variable [Fintype I]

theorem all_retains (p : I → Point D) (L : List I) (c : ℕ) (hall : ∀ i, i ∈ L) :
    retains (captured p) c (allLeaves p L) := by
  intro x hx
  obtain ⟨T, hT, hs⟩ := family_cover p L (captured p x)
    (Finset.card_pos.mp ((Nat.zero_le c).trans_lt hx)) (fun i _ => hall i) x
    (fun i hi => (mem_captured p x i).mp hi)
  exact ⟨T.toFinset, Finset.mem_image.mpr ⟨T, List.mem_toFinset.mpr hT, rfl⟩,
    fun i hi => List.mem_toFinset.mpr (hs i hi)⟩

theorem large_retains (p : I → Point D) (L : List I) (c : ℕ) (hall : ∀ i, i ∈ L) :
    retains (captured p) c (largeLeaves p L c) := by
  intro x hx
  obtain ⟨S, hS, hs⟩ := all_retains p L c hall x hx
  exact ⟨S, Finset.mem_filter.mpr ⟨hS, hx.trans_le (Finset.card_le_card hs)⟩, hs⟩

theorem union_retains (p : I → Point D) (L : List I) (c : ℕ) (hall : ∀ i, i ∈ L) :
    retains (captured p) c (singleJob ((largeLeaves p L c).biUnion id)) := by
  apply singleJob_retains
  intro x hx
  obtain ⟨S, hS, hs⟩ := large_retains p L c hall x hx
  exact fun _ hi => Finset.mem_biUnion.mpr ⟨S, hS, hs hi⟩

end
end Lumii.Localize
