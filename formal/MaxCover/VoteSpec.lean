import Lumii.Driver.VoteCliques
import Lumii.Driver.VoteStability

/-!
Vote certificate regressions for closed zero radius, empty votes, and a
clique peel whose deleted vertex is isolated but whose remainder has an edge.
-/

open Lumii.Driver.Consensus Lumii.SphereChart

namespace MaxCover.VoteSpec
noncomputable section
open scoped Classical

def zeroBox : AxisBox := ⟨0, 0, fun _ => le_rfl⟩

def coincidentVotes : Fin 2 → Space := fun _ => 0

theorem coincident_box : BoxCert coincidentVotes 0 2 zeroBox := by
  apply BoxCert.leaf
  simpa using Finset.card_le_univ (possible coincidentVotes 0 zeroBox)

theorem coincident_hits : hits coincidentVotes 0 0 = Finset.univ := by
  simp [hits, coincidentVotes]

private theorem coincident_mem (i : Fin 2) : coincidentVotes i ∈ zeroBox :=
  fun _ => ⟨le_rfl, le_rfl⟩

theorem coincident_clamp (y : Space) :
    zeroBox.clamp y = 0 ∧ hits coincidentVotes 0 y ⊆ hits coincidentVotes 0 0 := by
  have hmem := zeroBox.clamp_mem y
  have hz : zeroBox.clamp y = 0 := by
    apply PiLp.ext
    intro j
    exact le_antisymm (hmem j).2 (hmem j).1
  exact ⟨hz, hz ▸ hits_subset_clamp coincident_mem y⟩

theorem coincident_stable_hits {w : Fin 2 → Space}
    (hmove : ∀ i, dist (coincidentVotes i) (w i) ≤ 0) :
    meanVote coincidentVotes Finset.univ = 0 ∧
      hits w 0 0 = Finset.univ ∧ hits w 0 (meanVote w Finset.univ) = Finset.univ := by
  have hm : meanVote coincidentVotes Finset.univ = 0 := by
    simp [meanVote, coincidentVotes]
  have hS : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
  have hf := stable_fixed_hits (r := 0) (y := 0) le_rfl hmove (by simp)
  have hs := stable_mean_hits (r := 0) le_rfl hS hmove (by simp)
  rw [coincident_hits] at hf
  rw [hm, coincident_hits] at hs
  exact ⟨hm, hf, hs⟩

theorem coincident_mean_hits :
    hits coincidentVotes 0 (meanVote coincidentVotes Finset.univ) = Finset.univ :=
  (coincident_stable_hits (fun i => (dist_self (coincidentVotes i)).le)).2.2

theorem coincident_stable_depth {w : Fin 2 → Space}
    (hmove : ∀ i, dist (coincidentVotes i) (w i) ≤ 0) :
    (hits w 0 0).card = 2 ∧ ∀ z : Space, (hits w 0 z).card ≤ 2 := by
  apply stable_depth (v := coincidentVotes) (B := zeroBox) le_rfl le_rfl
  · simp [coincident_hits]
  · intro i j
    simpa only [add_zero, sub_zero] using coincident_mem i j
  · simpa only [add_zero] using coincident_box
  · exact hmove

theorem empty_box (v : Fin 0 → Space) : BoxCert v 0 0 zeroBox := by
  apply BoxCert.leaf
  simpa using Finset.card_le_univ (possible v 0 zeroBox)

theorem empty_clique (v : Fin 0 → Space) : CliqueCert (overlap v 0) Finset.univ 0 := by
  apply CliqueCert.card
  simp

theorem empty_hits (v : Fin 0 → Space) (y : Space) : (hits v 0 y).card = 0 :=
  Nat.eq_zero_of_le_zero ((empty_clique v).hits_bound rfl y)

def edge01 (i j : Fin 3) : Prop := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)

def edgePair : Finset (Fin 3) := {0, 1}

theorem edge_pair_clique : Clique edge01 edgePair := by
  intro i hi j hj hij
  simp only [edgePair, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact (hij rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hij rfl).elim

private theorem edge_pair_card : edgePair.card = 2 := by decide

theorem isolate_neighbors : neighbors edge01 Finset.univ 2 = ∅ := by
  simp [neighbors, edge01]

theorem edge_peel_rest : CliqueCert edge01 (Finset.univ.erase 2) 2 := by
  apply CliqueCert.card
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

theorem edge_peel : CliqueCert edge01 Finset.univ 2 := by
  refine CliqueCert.peel (i := 2) (Finset.mem_univ _) ?_ edge_peel_rest
  simp [isolate_neighbors]

/-- Even with no neighbors at the peeled vertex, the rest rules out budget one. -/
theorem edge_peel_rest_not_one : ¬ CliqueCert edge01 (Finset.univ.erase 2) 1 := by
  intro cert
  have hsub : edgePair ⊆ Finset.univ.erase 2 :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ _, by decide⟩
  have h := cert.bound edgePair hsub edge_pair_clique
  rw [edge_pair_card] at h
  omega

theorem edge_maximum :
    IsGreatest {m : ℕ | ∃ D, Clique edge01 D ∧ D.card = m} 2 :=
  edge_peel.maximum edge_pair_clique edge_pair_card

end
end MaxCover.VoteSpec
