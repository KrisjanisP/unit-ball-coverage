import Mathlib

/-!
Repeated labels share a slice of the payload pool. The directory uses raw
label positions, so probing needs neither a key comparison nor a list scan.
-/

namespace Lumii.Localize.Implicit.Slice

structure Store (V : Type) where
  dir : Array (ℕ × ℕ)
  pool : Array V

variable {P V : Type}

def probe (s : Store V) (a i : ℕ) : Option V :=
  s.dir[a]?.bind fun slot =>
    if i < slot.2 then s.pool[slot.1 + i]? else none

private def headers : ℕ → List (P × List V) → List (P × ℕ × ℕ)
  | _, [] => []
  | base, (p, vs) :: rows =>
    let len := vs.length
    (p, base, len) :: headers (base + len) rows

variable [DecidableEq P]

private def lookup (p : P) : List (P × ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | (q, slot) :: rest => if p = q then slot else lookup p rest

def build (L : List P) (F : P → List V) : Store V :=
  let rows := L.dedup.map fun p => (p, F p)
  let slots := headers 0 rows
  ⟨(L.map fun p => lookup p slots).toArray, (rows.flatMap Prod.snd).toArray⟩

theorem dir_size (L : List P) (F : P → List V) : (build L F).dir.size = L.length := by
  simp [build]

theorem pool_build (L : List P) (F : P → List V) :
    (build L F).pool = (L.dedup.flatMap F).toArray := by
  simp [build, List.flatMap_map]

theorem pool_size (L : List P) (F : P → List V) :
    (build L F).pool.size = (L.dedup.map (fun p => (F p).length)).sum := by
  rw [pool_build, List.size_toArray, List.length_flatMap]

private theorem lookup_spec (K : List P) (F : P → List V) (p : P) (i : ℕ)
    (pre : List V) (hp : p ∈ K) :
    let slot := lookup p (headers pre.length (K.map fun q => (q, F q)))
    (if i < slot.2 then (pre ++ K.flatMap F)[slot.1 + i]? else none) = (F p)[i]? := by
  induction K generalizing pre with
  | nil => simp at hp
  | cons q K ih =>
    simp only [List.map_cons, headers, lookup, List.flatMap_cons]
    by_cases h : p = q
    · subst q
      simp only [ite_true]
      split
      next hi =>
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_append_left hi]
      next hi => exact (List.getElem?_eq_none (le_of_not_gt hi)).symm
    · rw [ite_eq_right h, ← List.append_assoc]
      simpa only [List.length_append] using
        ih (pre ++ F q) ((List.mem_cons.mp hp).resolve_left h)

theorem probe_build [BEq P] [LawfulBEq P] (L : List P) (F : P → List V) (p : P) (i : ℕ) :
    probe (build L F) (L.idxOf p) i = if p ∈ L then (F p)[i]? else none := by
  rw [probe, pool_build]
  by_cases hp : p ∈ L
  · simp only [ite_eq_left hp, build, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_idxOf hp, Option.map_some, Option.bind_some]
    simpa only [List.length_nil, List.nil_append] using
      lookup_spec L.dedup F p i [] (List.mem_dedup.mpr hp)
  · simp [build, hp]

end Lumii.Localize.Implicit.Slice
