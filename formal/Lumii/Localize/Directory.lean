import Lumii.Localize.Slices
import Lumii.Localize.SiblingScan
import Lumii.Localize.Stream

/-!
Use the first target label having a given prefix as its address. Each
level has a raw directory indexed by target label. Repeated prefixes
share the same block in the child pool. `stamp` is a representation
map: only preprocessing computes indices by scanning. Every later
read gets the next address from the child record itself.
-/

open Lumii.SphereChart
namespace Lumii.Localize.Implicit.Addressed
noncomputable section
open scoped Classical

variable {n : ℕ} (B : Fin n → Space) (K : Axes) (j : Fin 3)

abbrev Table := Slice.Store (List ℝ × ℕ)

def stamp (u : Record n) : Record n × ℕ :=
  (u,(prefixes B K).idxOf u.2)

def table : Table :=
  let child := prefixes B (j :: K)
  Slice.build (prefixes B K) fun t =>
    (childrenList B K j t).map fun s => (s,child.idxOf s)

def fetch (D : Table) (r : Record n × ℕ) (i : ℕ) : Option (Record n × ℕ) :=
  (Slice.probe D r.2 i).map fun z => ((r.1.1,z.1),z.2)

theorem table_size : (table B K j).dir.size = n ∧ (table B K j).pool.size ≤ n := by
  constructor
  · rw [table,Slice.dir_size,prefixes_length]
  · simp only [table,Slice.pool_size,List.length_map,childrenList_eq]
    exact siblings_total B K j

theorem fetch_stamp (u : Record n) (i : ℕ) :
    fetch (table B K j) (stamp B K u) i =
      ((cursor B K j u)[i]?).map (stamp B (j :: K)) := by
  simp only [fetch,table,stamp,Slice.probe_build,childrenList_eq,cursor,List.getElem?_map]
  split
  · simp only [Option.map_map]
    rfl
  · rename_i h
    rw [siblings_missing B K j u.2 h]
    simp

def tip (r : Record n × ℕ) : Edge n :=
  if h : r.2 < n then (r.1.1,⟨r.2,h⟩) else (r.1.1,r.1.1)

private theorem prefix_at (i : ℕ) (h : i < n) :
    (prefixes B K)[i]? = some (K.map fun k => B ⟨i,h⟩ k) := by
  have hl : i < (List.finRange n).length := by simpa
  rw [prefixes,List.getElem?_map,List.getElem?_eq_getElem hl,List.getElem_finRange]
  rfl

theorem stamp_address (u : Record n) (hu : ∃ e, stem B K e = u) :
    (stamp B K u).2 < n ∧ stem B K (tip (stamp B K u)) = u := by
  have hm : u.2 ∈ prefixes B K := by
    obtain ⟨e,rfl⟩ := hu
    exact List.mem_map.mpr ⟨e.2,List.mem_finRange _,rfl⟩
  have hl := List.idxOf_lt_length_iff.mpr hm
  rw [prefixes_length] at hl
  refine ⟨hl,?_⟩
  rw [tip,dite_eq_left (show (stamp B K u).2 < n from hl)]
  refine Prod.ext ?_ ?_
  · rfl
  exact Option.some.inj ((prefix_at B K _ hl).symm.trans (List.getElem?_idxOf hm))

theorem tip_decode (hi : Function.Injective B) (hk : ∀ k, k ∈ K) (u : Record n)
    (hu : stem B K (decode B K u) = u) :
    tip (stamp B K u) = decode B K u := by
  apply stem_injective B hi K hk
  exact (stamp_address B K u ⟨_,hu⟩).2.trans hu.symm

end
end Lumii.Localize.Implicit.Addressed
