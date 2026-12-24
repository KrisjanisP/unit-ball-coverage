import Lumii.PlaneCut.Trace.Patterns
import Lumii.PlaneCut.Reduce.Catalogue

/-!
Materialize each candidate mask on the input support before removing
duplicates. The polynomial bound already applies before deduplication.
An extra mask need not appear on a sublist. Every actual query is
represented consistently on every sublist.
-/

namespace Lumii.PlaneCut.Trace
noncomputable section
open scoped Classical

variable {K Q R : Type} [Channels K] {P : Test K Q} {S : Test K R} {m : Mode}

def Patterns.encode (D : Patterns P m) (L : List K) : Finset (Finset K) :=
  ((D.list L).map fun U => L.toFinset.filter U).toFinset

theorem Patterns.encode_le (D : Patterns P m) (L : List K) :
    (D.encode L).card ≤ D.A * (1 + L.length)^D.h :=
  (List.toFinset_card_le _).trans (by rw [List.length_map]; exact D.size L)

theorem Patterns.encoded (D : Patterns P m) (L : List K) (q : Q) :
    ∃ U ∈ D.encode L, ∀ k ∈ L, k ∈ U ↔ P k q := by
  obtain ⟨V, hv, he⟩ := D.covers L q
  refine ⟨L.toFinset.filter V, List.mem_toFinset.mpr (List.mem_map_of_mem hv), ?_⟩
  intro k hk
  simp [hk, he k hk]

def Patterns.family (P : Test K Q) (E : Set K) := ∃ q, E = {k | P k q}

def Patterns.join (D : Patterns P m) (B : Patterns S m) : Reduce.Catalogue K where
  query E := Patterns.family P E ∨ Patterns.family S E
  masks L := Finset.map ⟨fun U : Finset K => (↑U : Set K), Finset.coe_injective⟩
    (D.encode L ∪ B.encode L)
  A := D.A + B.A
  h := max D.h B.h
  size L := by
    rw [Finset.card_map]
    refine (Finset.card_union_le _ _).trans ?_
    rw [add_mul]
    have h : 0 < 1 + L.length := by omega
    exact Nat.add_le_add
      ((D.encode_le L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (le_max_left _ _))))
      ((B.encode_le L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (le_max_right _ _))))
  covers L E h := by
    rcases h with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · obtain ⟨U, hu, he⟩ := D.encoded L q
      exact ⟨↑U, Finset.mem_map.mpr ⟨U, Finset.mem_union_left _ hu, rfl⟩, fun k hk => (he k hk).symm⟩
    · obtain ⟨U, hu, he⟩ := B.encoded L q
      exact ⟨↑U, Finset.mem_map.mpr ⟨U, Finset.mem_union_right _ hu, rfl⟩, fun k hk => (he k hk).symm⟩

end
end Lumii.PlaneCut.Trace
