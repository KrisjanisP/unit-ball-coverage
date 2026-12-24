import Lumii.Localize.AddressVisit

/-!
Coordinate counts for preprocessing and raw directory reads. A successful
read takes its entire coordinate list from the pool, even when the caller
supplies an arbitrary address and offset.
-/

open Lumii.SphereChart
namespace Lumii.Localize.Implicit.Addressed.Flow
noncomputable section
open scoped Classical

variable {n : ℕ} {B : Fin n → Space} {K J : Axes} {j : Fin 3} {s t : List ℝ}

theorem prefix_width (h : s ∈ prefixes B K) : s.length = K.length := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact List.length_map _

theorem pick_width (h : s ∈ pick B K j t) : s.length = K.length + 1 :=
  prefix_width (List.mem_filter.mp h).1

theorem child_width (h : s ∈ childrenList B K j t) : s.length = K.length + 1 := by
  rw [childrenList,(ordered_perm ..).mem_iff,List.mem_dedup] at h
  exact pick_width h

def PoolWidth (D : Table) : Prop := ∀ z ∈ D.pool, z.1.length ≤ 3

variable {D : Table}

private theorem level_width (h : K.length + J.length ≤ 3) (hd : D ∈ tables B K J) :
    PoolWidth D := by
  induction J generalizing K with
  | nil => simp [tables] at hd
  | cons j J ih =>
    rw [List.length_cons] at h
    rw [tables,List.mem_cons] at hd
    rcases hd with rfl | hd
    · intro z hz
      simp only [table,Slice.pool_build,List.mem_toArray,List.mem_flatMap] at hz
      obtain ⟨t,_,hz⟩ := hz
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
      exact (child_width hs).trans_le (by omega)
    · exact ih (by rw [List.length_cons]; omega) hd

theorem pool_width (hd : D ∈ tables B [] (List.finRange 3)) : PoolWidth D :=
  level_width (by simp) hd

theorem probe_width (hd : PoolWidth D) {a i : ℕ} {z : List ℝ × ℕ}
    (h : Slice.probe D a i = some z) : z.1.length ≤ 3 := by
  obtain ⟨slot,_,hs⟩ := Option.bind_eq_some_iff.mp h
  split at hs
  · exact hd z (Array.mem_of_getElem? hs)
  · contradiction

theorem fetch_width (hd : PoolWidth D) {u r : Tag n} {i : ℕ}
    (h : fetch D u i = some r) : r.1.2.length ≤ 3 := by
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
  exact probe_width hd hz

end
end Lumii.Localize.Implicit.Addressed.Flow
