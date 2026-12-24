import Lumii.Driver.Matching
import Lumii.Driver.Displacement
import Lumii.Driver.Exposed

/-!
The prescribed vote pairs are the diagonal of the encoding. One crossed
pair can be feasible in isolation. It never improves the best diagonal
score; this is a statement about values, even when maximizers differ.
-/

open Lumii.SphereChart Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver.Consensus
noncomputable section
open scoped Classical

variable {n : ℕ}

def StrictCloud (p : Fin n → Space) : Prop := Cloud p ∧ Separated p ∧ Exposed p

theorem strict_clouds (v : Fin n → Space) (hr : ∀ i j, ∃ t : ℚ, v i j = (t : ℝ)) :
    StrictCloud (source v) ∧ StrictCloud (target v) := by
  obtain ⟨hp,hq⟩ := vote_clouds v hr
  obtain ⟨dp,dq⟩ := cloud_spacing v
  obtain ⟨ep,eq⟩ := exposed_clouds v
  exact ⟨⟨hp,dp,ep⟩,⟨hq,dq,eq⟩⟩

def diagonal (v : Fin n → Space) (t : Space) :=
  (covered v t).toFinset.image (fun i => (i,i))

theorem diagonal_card (v : Fin n → Space) (t : Space) :
    (diagonal v t).card = (covered v t).length := by
  rw [diagonal, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      List.toFinset_card_of_nodup (covered_nodup v t)]

private theorem diagonal_mem (v : Fin n → Space) (t : Space) (i : Fin n) :
    (i,i) ∈ contacts (source v) (target v) t ↔ i ∈ covered v t := by
  have h : shifts (source v) (target v) (i,i) = v i := by
    change source v i + v i - source v i = v i
    abel
  rw [contacts, Finset.mem_filter, h, mem_covered]
  exact and_iff_right (Finset.mem_univ _)

theorem diagonal_subset (v : Fin n → Space) (t : Space) :
    diagonal v t ⊆ contacts (source v) (target v) t := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  exact (diagonal_mem v t i).mpr (List.mem_toFinset.mp hi)

theorem isolated (v : Fin n → Space) (t : Space) :
    contacts (source v) (target v) t = diagonal v t ∨
      ∃ i j, i ≠ j ∧ contacts (source v) (target v) t = {(i,j)} := by
  by_cases h : ∃ i j, i ≠ j ∧ (i,j) ∈ contacts (source v) (target v) t
  · obtain ⟨i,j,hij,he⟩ := h
    right
    refine ⟨i,j,hij, Finset.ext fun ⟨k,l⟩ => ?_⟩
    rw [Finset.mem_singleton]
    refine ⟨fun hf => ?_, fun hkl => hkl.symm ▸ he⟩
    by_contra hne
    have hle := contacts_close he hf
    simp only [shifts] at hle
    exact (distinct_shift v i j k l hij (Ne.symm hne)).not_ge hle
  · left
    apply Finset.Subset.antisymm _ (diagonal_subset v t)
    rintro ⟨i,j⟩ he
    have hij : i = j := by by_contra hne; exact h ⟨i,j,hne,he⟩
    subst j
    exact Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr ((diagonal_mem v t i).mp he), rfl⟩

theorem contact_bound (v : Fin n → Space) (x : Space)
    (hx : ∀ y, (covered v y).length ≤ (covered v x).length) (t : Space) :
    (contacts (source v) (target v) t).card ≤ (covered v x).length := by
  rcases isolated v t with h | ⟨i,_,_,h⟩
  · rw [h, diagonal_card]
    exact hx t
  · rw [h, Finset.card_singleton]
    apply le_trans _ (hx (v i))
    have hi : i ∈ covered v (v i) := (mem_covered ..).mpr (by simp)
    exact List.length_pos_of_mem hi

/-- The two lists may be presented in independent orders. In every
order the same optimal vote centre gives a largest matching. -/
theorem unpaired_votes (v : Fin n → Space) (x : Space)
    (hx : ∀ y, (covered v y).length ≤ (covered v x).length)
    (σ τ : Equiv.Perm (Fin n)) :
    let p := source v ∘ σ
    let q := target v ∘ τ
    MatchingAt p q x (contacts p q x) ∧
      (contacts p q x).card = (covered v x).length ∧
      MatchingOpt p q (covered v x).length := by
  obtain ⟨hp,hq⟩ := cloud_spacing v
  have hs : Separated (source v ∘ σ) := fun i j h => hp _ _ (σ.injective.ne h)
  have ht : Separated (target v ∘ τ) := fun i j h => hq _ _ (τ.injective.ne h)
  have hbound (t : Space) :
      (contacts (source v ∘ σ) (target v ∘ τ) t).card ≤ (covered v x).length := by
    rw [contacts_reorder]
    exact contact_bound v x hx t
  have he : (contacts (source v ∘ σ) (target v ∘ τ) x).card = (covered v x).length := by
    refine le_antisymm (hbound x) ?_
    rw [contacts_reorder, ← diagonal_card]
    exact Finset.card_le_card (diagonal_subset v x)
  refine ⟨contacts_matching hs ht x, he, ?_⟩
  rw [← he]
  exact contacts_opt hs ht fun y => (hbound y).trans he.ge

/-- There are n points in each cloud. The tape interleaves the two
lists. The objective treats all n squared pairs on equal terms. -/
def UnpairedCount (P : Machine) (T S : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (p q : Fin n → Space), StrictCloud p → StrictCloud q →
    ∃ k, MatchingOpt p q k ∧
      RunsOn P (start () (fun i => (p i,q i))) ⟨[(k:ℝ)],[],[],[]⟩ (T n) (S n)

end
end Lumii.Driver.Consensus
