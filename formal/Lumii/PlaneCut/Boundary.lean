import Lumii.PlaneCut.Sweep
import Lumii.PlaneCut.Edges
import Lumii.PlaneCut.Cells
import Lumii.PlaneCut.Buckets

/-!
Lemma 4.3: restrict a parent record to an open edge. The score starts
with the parent offset. A supporting circle remains in the initial sum,
earning both weights, even when it supplies no events.
-/

open Set Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut
noncomputable section

abbrev Key := Plane × ℝ
abbrev Weight := Key → ℝ
abbrev Answer := Plane × ℝ

def Edge.region (e : Edge) : Set Plane := e.path '' Ioo e.lo e.hi

def Edge.values (e : Edge) (inside outside : Weight) (k : Key) (t : ℝ) : ℝ :=
  contrib inside outside k (e.path t)

theorem Edge.stable (e : Edge) (F : Finset Key) (inside outside : Weight) :
    Sweep.Stable F e.contacts (e.values inside outside) e.lo e.hi := by
  intro k _ a c ha hc hgap x hx y hy
  have sub : Ioo a c ⊆ Ioo e.lo e.hi := Ioo_subset_Ioo ha hc
  rcases e.complete k with h | h
  · simp [values, contrib, h x (sub hx), h y (sub hy)]
  · have hc' : IsPreconnected (e.path '' Ioo a c) :=
      isPreconnected_Ioo.image e.path (e.cont.mono sub)
    apply contrib_eq inside outside hc' (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    rintro _ ⟨t, ht, rfl⟩ he
    exact hgap t (h t (sub ht) he) ht

/-- Every contact record is charged to exactly one group. -/
theorem Edge.incidence_bound (e : Edge) (F : Finset Key) :
    ∑ t ∈ Sweep.events F e.contacts, (Sweep.tied F e.contacts t).card ≤ 2 * F.card := by
  rw [Sweep.incidence_count]
  calc
    _ ≤ ∑ _ ∈ F, 2 := Finset.sum_le_sum fun k _ => e.sparse k
    _ = _ := by simp [Nat.mul_comm]

/-- Score one initial point, then sweep the sparse contact stream. -/
def Edge.search (e : Edge) (F : Finset Key) (inside outside : Weight) (b : ℝ) : Answer :=
  let r := Sweep.start F (e.values inside outside) b e.lo e.hi
    (Sweep.sortedGroups F e.contacts)
  (e.path r.1, r.2)

theorem Edge.search_spec (e : Edge) (F : Finset Key) (inside outside : Weight) (b : ℝ) :
    Maximizes e.region (fun x => b + realScore F inside outside x)
      (e.search F inside outside b) := by
  obtain ⟨ts, hs, hm, he⟩ := Sweep.sortedGroups_spec F e.contacts
  have h := Sweep.start_spec (e.stable F inside outside) b e.proper
    (fun k _ => e.interior k) hs hm
  change Sweep.sortedGroups F e.contacts = Sweep.buckets F e.contacts ts at he
  rw [← he] at h
  refine ⟨mem_image_of_mem _ h.1, h.2.1, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact h.2.2 t ht

end
end Lumii.PlaneCut
