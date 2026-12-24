import Lumii.Localize.Online

/-!
Count one unit per label occurrence and one setup unit per online leaf.
Each coordinate at most doubles the total length, and every leaf in
dimension three has a label to pay for setup.
-/

open Lumii.SphereChart Lumii.ScoreBound
namespace Lumii.Localize.Implicit

private theorem leaves_volume {I : Type} {D : ℕ} (p : I → Point D)
    (J : List (Fin D)) (L : List I) :
    ((leaves p J L).map List.length).sum ≤ 2 ^ J.length * L.length := by
  induction J generalizing L with
  | nil => simp [leaves]
  | cons j J ih =>
    rw [leaves, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
      List.map_map, List.length_cons, pow_succ, Nat.mul_assoc]
    refine (List.sum_le_sum (g := fun Y => 2 ^ J.length * Y.length) (fun Y _ => ih Y)).trans ?_
    rw [List.sum_map_mul_left]
    exact Nat.mul_le_mul_left _ (strips_length_sum _ _)

private theorem bill_one_perm {I : Type} {U V : List (List I)}
    (h : List.Forall₂ List.Perm U V) : bill 1 U = bill 1 V := by
  unfold bill
  induction h with
  | nil => rfl
  | cons hxy _ ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      hxy.length_eq, ih]

theorem online_volume {n : ℕ} (p B : Fin n → Space) (hi : Function.Injective B)
    (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j) :
    bill 1 (online p B) ≤ 16 * n^2 := by
  let L : List (Edge n) := Finset.univ.toList
  have hn : L.Nodup := Finset.nodup_toList _
  rw [bill_one_perm (online_perm p B hg),
    bill_one_perm (batches_perm p B hi L hn (by simp [L]))]
  calc
    _ ≤ ((family (keys p B) L).map (fun X => 2 * X.length)).sum := by
      simp only [bill, pow_one]
      apply List.sum_le_sum
      intro X hX
      obtain ⟨i, hmem⟩ := (family_box (by decide) (keys p B) L hX).1
      have := List.length_pos_of_mem (show i ∈ X by simpa using hmem)
      omega
    _ ≤ 2 * (2 ^ (List.finRange 3).length * L.length) := by
      rw [List.sum_map_mul_left]
      exact Nat.mul_le_mul_left _ (leaves_volume (keys p B) (List.finRange 3) L)
    _ = _ := by
      rw [List.length_finRange, show L.length = n^2 by simp [L, Edge, sq], ← Nat.mul_assoc]
      rfl

end Lumii.Localize.Implicit
