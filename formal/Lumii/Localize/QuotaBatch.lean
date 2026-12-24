import Lumii.Localize.QuotaPlace
import Lumii.Localize.Leaves

/-! Run the local quota searches with unit weights, then offer the reference at count zero. -/

open Lumii.ScoreBound Lumii.WeightScript Lumii.Reduction

namespace Lumii.Localize.Profile

noncomputable section
open scoped Classical

def quotaLeaf {I : Type} (d : ℕ) (p : I → Point (d+2)) (z : Point (d+2))
    (X : List I) : Code (Point (d+2)) I :=
  .bank Finset.univ (fun j => .var (X.get j))
    (placeProfile (List.finRange X.length) d (p ∘ X.get) (fun _ => 1) (fun _ => true) z).compile

def quotaBatch {I : Type} (d : ℕ) (p : I → Point (d+2)) (z : Point (d+2))
    (U : List (List I)) : Code (Point (d+2)) I :=
  .seq (Code.batch U (quotaLeaf d p z)) (.offer z)

private theorem leaf_intOffers {I : Type} (d : ℕ) (p : I → Point (d+2)) (z : Point (d+2))
    (X : List I) :
    intOffers (quotaLeaf d p z X) (fun _ => 1) 0 =
      intOffers (placeProfile (List.finRange X.length) d (p ∘ X.get)
        (fun _ => 1) (fun _ => true) z).compile (fun _ => 1) 0 := by
  simp only [quotaLeaf, intOffers, Finset.mem_univ, ↓reduceIte, evalInt]

private theorem intOffers_batch {Y I A : Type} (L : List A) (f : A → Code Y I)
    (w : I → ℤ) (b : ℤ) :
    intOffers (Code.batch L f) w b = L.flatMap (fun a => intOffers (f a) w b) := by
  unfold Code.batch
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.foldr_cons, intOffers, List.flatMap_cons, ih]

private theorem batch_natOffers {I : Type} (d : ℕ) (p : I → Point (d+2)) (z : Point (d+2))
    (U : List (List I)) :
    natOffers (quotaBatch d p z U) (fun _ => 1) =
      U.flatMap (fun X => natOffers (quotaLeaf d p z X) (fun _ => 1)) ++ [(z, 0)] := by
  simp only [natOffers, quotaBatch, intOffers, intOffers_batch, List.map_append, List.map_flatMap,
    List.map_singleton, Int.toNat_zero]

private theorem leaf_count {I : Type} [Fintype I] {d : ℕ} (p : I → Point (d+2))
    (X : List I) (hn : X.Nodup) (x : Point (d+2)) :
    hitCount (p ∘ X.get) (fun _ => 1) (fun _ => true) x =
      ((captured p x).filter (· ∈ X)).card := by
  classical
  calc
    _ = (captured (p ∘ X.get) x).card := by simp [hitCount, captured, ballHit]
    _ = _ := by
      refine Finset.card_bij (fun j _ => X.get j) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨(mem_captured ..).mpr
          ((mem_captured (p ∘ X.get) x j).mp hj), X.get_mem j⟩
      · exact fun _ _ _ _ h => hn.get_inj_iff.mp h
      · intro i hi
        obtain ⟨hc, hX⟩ := Finset.mem_filter.mp hi
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hX
        exact ⟨j, (mem_captured ..).mpr ((mem_captured p x (X.get j)).mp hc), rfl⟩

theorem batch_dominates {I : Type} [Fintype I] (d : ℕ) (p : I → Point (d+2))
    (z : Point (d+2)) (U : List (List I)) (hn : ∀ X ∈ U, X.Nodup)
    (hc : ∀ x, (captured p x).Nonempty → ∃ X ∈ U, ∀ i ∈ captured p x, i ∈ X) :
    Dominates (fun x => (captured p x).card) (fun x => dist x z ^ 2)
      (natOffers (quotaBatch d p z U) (fun _ => 1)) := by
  classical
  have leaf (X : List I) (hX : X ∈ U) :
      Dominates (fun x => ((captured p x).filter (· ∈ X)).card) (fun x => dist x z ^ 2)
        (natOffers (quotaLeaf d p z X) (fun _ => 1)) := by
    have hcount : hitCount (p ∘ X.get) (fun _ => 1) (fun _ => true) =
        fun x => ((captured p x).filter (· ∈ X)).card := funext (leaf_count p X (hn X hX))
    simpa only [natOffers, Nat.cast_one, leaf_intOffers, hcount] using
      (place_dominates (List.finRange X.length) List.mem_finRange d (p ∘ X.get)
        (fun _ => 1) (fun _ => true) z (fun _ => zero_le_one))
  rw [batch_natOffers]
  constructor
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨X, hX, hu⟩ := List.mem_flatMap.mp hu
      exact ((leaf X hX).1 u hu).trans (Finset.card_le_card (Finset.filter_subset _ _))
    · obtain rfl := List.mem_singleton.mp hu
      exact Nat.zero_le _
  · intro x
    rcases (captured p x).eq_empty_or_nonempty with h | h
    · exact ⟨(z, 0), List.mem_append_right _ (List.mem_singleton_self _), by simp [h], by simp⟩
    · obtain ⟨X, hX, hx⟩ := hc x h
      obtain ⟨u, hu, hl, hd⟩ := (leaf X hX).2 x
      change ((captured p x).filter (· ∈ X)).card ≤ u.2 at hl
      rw [Finset.filter_true_of_mem hx] at hl
      exact ⟨u, List.mem_append_left _ (List.mem_flatMap.mpr ⟨X, hX, hu⟩), hl, hd⟩

theorem batch_nonneg {I : Type} (d : ℕ) (p : I → Point (d+2)) (z : Point (d+2))
    (U : List (List I)) :
    ∀ u ∈ intOffers (quotaBatch d p z U) (fun _ => 1) 0, 0 ≤ u.2 := by
  intro u hu
  rw [quotaBatch, intOffers, intOffers_batch, intOffers, List.mem_append] at hu
  rcases hu with hu | hu
  · obtain ⟨X, _, hu⟩ := List.mem_flatMap.mp hu
    rw [leaf_intOffers] at hu
    let P := placeProfile (List.finRange X.length) d (p ∘ X.get) (fun _ => 1) (fun _ => true) z
    have hc : (intOffers P.compile (fun _ => 1) 0).map (fun v => (v.1, (v.2 : ℝ))) =
        offers P.compile (fun _ => 1) 0 := by
      simpa only [Int.cast_one, Int.cast_zero] using offers_cast P.compile (fun _ => 1) 0
    have hm : (u.1, (u.2 : ℝ)) ∈ offers P.compile (fun _ => 1) 0 := by
      rw [← hc]
      exact List.mem_map_of_mem hu
    have h : 0 ≤ (u.2 : ℝ) :=
      seen_nonneg (fun _ => zero_le_one) ((compile_seen P (fun _ => 1) _).1 hm)
    exact_mod_cast h
  · obtain rfl := List.mem_singleton.mp hu
    exact le_rfl

end
end Lumii.Localize.Profile
