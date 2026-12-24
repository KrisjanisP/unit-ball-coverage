import Lumii.Localize.Trie

/-!
Count merged stream entries across all recursive calls, but measure the
largest active set at a single call. Neither count includes a local solver.
-/

open Lumii.SphereChart
namespace Lumii.Localize.Implicit
noncomputable section
open scoped Classical

variable {n : ℕ}

def loads (p B : Fin n → Space) : Axes → Axes → Finset (Record n) → ℕ
  | _, [], _ => 0
  | K, j :: J, A => (next B K j A).card +
      ((roll p B K j A).map (loads p B (j :: K) J)).sum

def width (p B : Fin n → Space) : Axes → Axes → Finset (Record n) → ℕ
  | _, [], A => A.card
  | K, j :: J, A => max A.card ((roll p B K j A).toFinset.sup (width p B (j :: K) J))

theorem roll_visits (p B : Fin n → Space) (K : Axes) (j : Fin 3) (A : Finset (Record n)) :
    ((roll p B K j A).map Finset.card).sum ≤ 2 * (next B K j A).card := by
  rw [roll, List.map_map]
  refine (List.sum_le_sum (g := List.length) (fun X _ => X.toFinset_card_le)).trans ?_
  simpa only [Finset.length_toList] using strips_length_sum (key p j) (next B K j A).toList

theorem loads_bound (p B : Fin n → Space) (K J : Axes) (L : List (Edge n)) (hf : Full B K L) :
    loads p B K J (active B K L) ≤ (2 ^ J.length - 1) * L.length := by
  induction J generalizing K L with
  | nil => simp [loads]
  | cons j J ih =>
    rw [loads, next_active B K j L hf, roll_active p B K j L hf, List.map_map]
    have hc : (active B (j :: K) L).card ≤ L.length := by
      simpa only [active, List.length_map] using (L.map (stem B (j :: K))).toFinset_card_le
    let v := key p j ∘ stem B (j :: K)
    calc
      _ ≤ L.length + ((strips v L).map (fun Y => (2 ^ J.length - 1) * Y.length)).sum := by
        refine Nat.add_le_add hc (List.sum_le_sum fun Y hy => ?_)
        exact ih (j :: K) Y (full_step p B K j L hf hy)
      _ ≤ L.length + (2 ^ J.length - 1) * (2 * L.length) := by
        rw [List.sum_map_mul_left]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (strips_length_sum v L)) _
      _ ≤ _ := by
        rw [← Nat.mul_assoc, add_comm, ← Nat.succ_mul, List.length_cons, pow_succ]
        apply Nat.mul_le_mul_right
        have := Nat.one_le_pow J.length 2 (by decide)
        omega

theorem width_bound (p B : Fin n → Space) (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j)
    (K J : Axes) (A : Finset (Record n)) : width p B K J A ≤ 6 ^ J.length * A.card := by
  induction J generalizing K A with
  | nil => simp [width]
  | cons j J ih =>
    rw [width]
    refine max_le (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))) ?_
    refine Finset.sup_le fun X hx => (ih (j :: K) X).trans ?_
    rw [List.length_cons, pow_succ, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (width_step p B K j hg A (List.mem_toFinset.mp hx))

end
end Lumii.Localize.Implicit
