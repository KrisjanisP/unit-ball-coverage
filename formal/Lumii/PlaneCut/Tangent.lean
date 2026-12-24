import Lumii.PlaneCut.Boundary

/-! One crossing and one tangency at the same parameter. Testing only
the adjacent open intervals would return at most two instead of four. -/

open Set Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut.Tangent
noncomputable section

def cross : Key := (point 0 1, 1)
def tangent : Key := (point 1 0, 1)
def S : Finset Key := {cross, tangent}
def inside : Weight := fun k => if k = cross then 2 else 1
def outside : Weight := fun k => if k = cross then 1 else 0
def e : Edge := Edge.wall 0 (-1) 1 (by norm_num)

theorem keys_ne : cross ≠ tangent := by
  intro h
  have h' := congrArg (fun k : Key => k.1 0) h
  norm_num [cross, tangent, point] at h'

theorem score_profile (t : ℝ) (ht : t ∈ Ioo (-1) 1) :
    realScore S inside outside (e.path t) =
      if t < 0 then 1 else if t = 0 then 4 else 2 := by
  classical
  have hc : ‖point 0 t - (point 0 1)‖ ^ 2 = (t - 1)^2 := by
    simp [norm_sq_plane, point]
  have hd : ‖point 0 t - (point 1 0)‖ ^ 2 = 1 + t^2 := by
    simp [norm_sq_plane, point]
  have hpne : point 1 0 ≠ point 0 1 := by
    intro hp
    apply keys_ne
    simp [cross, tangent, hp]
  simp only [e, Edge.wall, realScore, S, Finset.sum_insert,
    Finset.mem_singleton, keys_ne, not_false_eq_true, Finset.sum_singleton]
  simp only [inside, outside, ite_true, cross, tangent, hc, hd, Prod.mk.injEq, hpne]
  have hsq : 0 ≤ t^2 := sq_nonneg t
  rcases ht with ⟨hl, hu⟩
  by_cases hn : t < 0
  · have h1 : 1 < (t - 1)^2 := by nlinarith
    have h2 : 1 < 1 + t^2 := by nlinarith
    simp [hn, not_le_of_gt h1, not_le_of_gt h2, le_of_lt h1, le_of_lt h2]
  · by_cases hz : t = 0
    · subst t
      norm_num
    · have hp : 0 < t := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hz)
      have h1 : (t - 1)^2 < 1 := by nlinarith
      have h2 : 1 < 1 + t^2 := by nlinarith
      simp [hn, hz, le_of_lt h1, not_le_of_gt h1,
        not_le_of_gt h2, le_of_lt h2]

theorem tied_zero : Sweep.tied S e.contacts 0 = S := by
  classical
  ext k
  simp only [Sweep.tied, Finset.mem_filter]
  constructor
  · exact And.left
  · intro hk
    refine ⟨hk, ?_⟩
    change 0 ∈ wallContacts 0 (-1) 1 k
    apply (mem_wallContacts_iff 0 (-1) 1 k 0).2
    have hk' : k = cross ∨ k = tangent := by simpa [S] using hk
    rcases hk' with rfl | rfl <;>
      norm_num [cross, tangent, norm_sq_plane, point]

theorem search_result : e.search S inside outside 0 = (point 0 0, 4) := by
  have h := e.search_spec S inside outside 0
  obtain ⟨t, ht, he⟩ := h.1
  have hzero : point 0 0 ∈ e.region := by
    exact ⟨0, by norm_num [e, Edge.wall], rfl⟩
  have hmax := h.2.2 (point 0 0) hzero
  have hzscore := score_profile 0 (by norm_num)
  have htscore := score_profile t (by simpa [e, Edge.wall] using ht)
  have hzscore' : realScore S inside outside (point 0 0) = 4 := by
    simpa [e, Edge.wall] using hzscore
  have hvalue : (e.search S inside outside 0).2 =
      realScore S inside outside (e.path t) := by
    simpa [← he] using h.2.1
  have htzero : t = 0 := by
    simp only [zero_add] at hmax
    rw [hzscore', hvalue, htscore] at hmax
    by_contra hn
    rw [ite_eq_right hn] at hmax
    split at hmax <;> norm_num at hmax
  subst t
  apply Prod.ext
  · simpa [e, Edge.wall] using he.symm
  · simpa [e, Edge.wall] using hvalue.trans hzscore

end
end Lumii.PlaneCut.Tangent
