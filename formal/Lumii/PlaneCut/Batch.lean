import Lumii.PlaneCut.Boundary

/-! Numbers of contact records, groups and score summands read by the sweep. -/

open Lumii.SphereChart

namespace Lumii.PlaneCut
noncomputable section

namespace Sweep

theorem group_charge (e : Edge) (F : Finset Key) :
    let gs := sortedGroups F e.contacts
    (gs.map (fun g => g.2.card)).sum = (emitted F e.contacts).length ∧
      (emitted F e.contacts).length ≤ 2 * F.card ∧
      gs.length ≤ (emitted F e.contacts).length := by
  classical
  obtain ⟨ts, hs, hm, he⟩ := sortedGroups_spec F e.contacts
  have hn : ts.Nodup := hs.imp (fun h => ne_of_lt h)
  have hset : ts.toFinset = events F e.contacts := by
    ext t
    simpa [events] using hm t
  have hsum : ((sortedGroups F e.contacts).map (fun g => g.2.card)).sum =
      ∑ t ∈ events F e.contacts, (tied F e.contacts t).card := by
    rw [he]
    simp only [List.map_map]
    rw [← List.sum_toFinset _ hn, hset]
    rfl
  have hlen : (emitted F e.contacts).length =
      ∑ t ∈ events F e.contacts, (tied F e.contacts t).card := by
    rw [emitted_length, incidence_count]
  have hgroups : ∀ g ∈ sortedGroups F e.contacts, 1 ≤ g.2.card := by
    intro g hg
    apply Finset.Nonempty.card_pos
    rw [he] at hg
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
    obtain ⟨k, hk, hkt⟩ := Finset.mem_biUnion.mp ((hm t).mp ht)
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkt⟩⟩
  have hgroupbound := List.length_le_sum_of_one_le
    ((sortedGroups F e.contacts).map (fun g => g.2.card)) (by
      intro n hn
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hn
      exact hgroups g hg)
  simp only [List.length_map] at hgroupbound
  exact ⟨hsum.trans hlen.symm, by rw [hlen]; exact e.incidence_bound F,
    hgroupbound.trans_eq (hsum.trans hlen.symm)⟩

def evaluations {K : Type*} : List (ℝ × Finset K) → ℕ
  | [] => 0
  | g :: gs => 4 * g.2.card + evaluations gs

theorem evaluations_eq {K : Type*} (gs : List (ℝ × Finset K)) :
    evaluations gs = 4 * (gs.map (fun g => g.2.card)).sum := by
  induction gs with
  | nil => simp [evaluations]
  | cons g gs ih => simp [evaluations, ih, Nat.mul_add]

theorem evaluation_bound (e : Edge) (F : Finset Key) :
    F.card + evaluations (sortedGroups F e.contacts) ≤ 9 * F.card := by
  have h := group_charge e F
  dsimp only at h
  rw [evaluations_eq, h.1]
  omega

end Sweep
end
end Lumii.PlaneCut
