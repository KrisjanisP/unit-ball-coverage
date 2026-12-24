import Lumii.Localize.Spaced
import Lumii.Localize.Greedy
import Lumii.Localize.AddressUnique

/-! On the spaced clouds, even after snapping, the first axis splits all pairs
into singleton windows. The addressed walk visits these in first-key order. -/

open Lumii.SphereChart Lumii.Driver.Consensus

namespace Lumii.Localize.Implicit
noncomputable section

variable {n : ℕ} (B : Fin n → Space)
  (hc : ∀ i k, B i k ≤ spacedQ n i k ∧ spacedQ n i k ≤ B i k + 1)
  (hi : Function.Injective B)
  (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j)

include hc in
private theorem spaced_key_gap {e f : Edge n} (hne : e ≠ f)
    (hle : keys (spacedP n) B e 0 ≤ keys (spacedP n) B f 0) :
    keys (spacedP n) B e 0 + 4 < keys (spacedP n) B f 0 := by
  have h := spaced_shifts_first_gap hne
  simp only [keys, shifts, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at h hle ⊢
  rcases le_abs.mp h with h | h <;>
    linarith only [h, hle, (hc e.2 0).1, (hc e.2 0).2, (hc f.2 0).1, (hc f.2 0).2]

private theorem windows_of_gap {I : Type} (v : I → ℝ) (L : List I)
    (h : L.Pairwise (fun i j => v i + 4 < v j)) :
    windows v L = L.map (fun i => [i]) := by
  induction L with
  | nil => rw [windows, List.map_nil]
  | cons i L ih =>
    have ht := ih h.of_cons
    rw [windows, List.map_cons]
    cases L with
    | nil => exact congrArg (List.cons [i]) ht
    | cons j L =>
      have h4 : v i + 4 < v j := (List.pairwise_cons.mp h).1 j List.mem_cons_self
      have h2 : v i + 2 < v j := by linarith only [h4]
      simp only [front, rest, List.takeWhile_cons, List.dropWhile_cons, decide_eq_true_eq,
        ite_eq_right h4.not_ge, ite_eq_right h2.not_ge, ht]

private theorem leaves_singleton {I : Type} (p : I → Space) (J : Axes) (e : I) :
    leaves p J [e] = [[e]] := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    rw [leaves, strips, List.perm_singleton.mp (ordered_perm _ [e]),
      windows_of_gap _ _ (List.pairwise_singleton _ e), List.map_singleton,
      List.flatMap_singleton, ih]

include hc in
theorem spaced_family_eq (L : List (Edge n)) (hn : L.Nodup) :
    family (keys (spacedP n) B) L =
      (ordered (fun e => keys (spacedP n) B e 0) L).map (fun e => [e]) := by
  let v := fun e => keys (spacedP n) B e 0
  have hs : (ordered v L).Pairwise (fun e f => v e + 4 < v f) :=
    ((ordered_sorted v L).and ((ordered_perm v L).nodup_iff.mpr hn)).imp
      fun h => spaced_key_gap B hc h.2 h.1
  rw [family, show List.finRange 3 = [0,1,2] from rfl, leaves, strips,
    windows_of_gap v _ hs, List.flatMap_map, List.map_eq_flatMap]
  exact List.flatMap_congr fun e _ => leaves_singleton _ _ e

private theorem eq_of_perm_singletons {I : Type} {U : List (List I)} {L : List I}
    (h : List.Forall₂ List.Perm U (L.map (fun i => [i]))) :
    U = L.map (fun i => [i]) := by
  induction L generalizing U with
  | nil => exact List.forall₂_nil_right_iff.mp h
  | cons i L ih =>
    rw [List.map_cons] at h ⊢
    cases h with
    | cons hx ht => rw [List.perm_singleton.mp hx, ih ht]

include hc hi hg in
theorem spaced_online_eq :
    online (spacedP n) B =
      (ordered (fun e => keys (spacedP n) B e 0) Finset.univ.toList).map (fun e => [e]) := by
  have hb := batches_perm (spacedP n) B hi Finset.univ.toList (Finset.nodup_toList _)
    (fun e => Finset.mem_toList.mpr (Finset.mem_univ e))
  rw [spaced_family_eq B hc _ (Finset.nodup_toList _)] at hb
  have ho := online_perm (spacedP n) B hg
  rw [eq_of_perm_singletons hb] at ho
  exact eq_of_perm_singletons ho

include hc hi hg in
theorem spaced_online_lengths :
    (online (spacedP n) B).length = n^2 ∧ ∀ X ∈ online (spacedP n) B, X.length = 1 := by
  rw [spaced_online_eq B hc hi hg]
  constructor
  · rw [List.length_map, (ordered_perm _ _).length_eq, Finset.length_toList]
    simp [sq]
  · intro X hX
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hX
    rfl

open Addressed

include hc hi hg in
theorem spaced_walk_lengths {V : List (List (Edge n))} {t b : ℕ}
    (h : Walk (spacedP n) (List.finRange 3) (tables B [] (List.finRange 3))
      (initial n) V t b) :
    V.length = n^2 ∧ ∀ X ∈ V, X.length = 1 := by
  rw [walk_eq_online (spacedP n) B hi hg h]
  exact spaced_online_lengths B hc hi hg

theorem spaced_greedy_walk (n : ℕ) :
    ∃ B : Fin n → Space,
      (∀ i k, B i k ≤ spacedQ n i k ∧ spacedQ n i k ≤ B i k + 1) ∧
      Function.Injective B ∧ (∀ i k j, B i j < B k j → B i j + 1 < B k j) ∧
      (∀ k, (ordered (fun i => spacedQ n i k) (List.finRange n)).map (fun i => (i, B i k)) =
        greedy (fun i => spacedQ n i k) (List.finRange n)) ∧
      Walk (spacedP n) (List.finRange 3) (tables B [] (List.finRange 3))
        (initial n) (online (spacedP n) B)
        (events (spacedP n) B [] (List.finRange 3) (startList n))
        (live (spacedP n) B [] (List.finRange 3) (startList n)) ∧
      (online (spacedP n) B).length = n^2 ∧ ∀ X ∈ online (spacedP n) B, X.length = 1 := by
  obtain ⟨B, hc, hg, hi, hout⟩ := greedy_separated (spacedQ n) (spacedQ_separated n)
  exact ⟨B, hc, hi, hg, hout, walk_online (spacedP n) B hi hg, spaced_online_lengths B hc hi hg⟩

end
end Lumii.Localize.Implicit
