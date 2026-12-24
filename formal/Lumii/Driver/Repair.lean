import Lumii.Driver.Isolated

/-! A single crossed contact may tie the best prescribed count while
missing every vote. In that case the last vote is an optimal centre.
The same code returns the origin when the input is empty. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus
noncomputable section
open scoped Classical

def fallback {n : ℕ} (v : Fin n → Space) :=
  (List.finRange n).foldl (fun _ i => v i) 0

def repair {n : ℕ} (v : Fin n → Space) (t : Space) :=
  if (covered v t).length = 0 then fallback v else t

theorem fallback_hit {n : ℕ} (v : Fin n → Space) (i : Fin n) :
    1 ≤ (covered v (fallback v)).length := by
  have fold (L : List (Fin n)) (j : Fin n) :
      ∃ k, L.foldl (fun _ l => v l) (v j) = v k := by
    induction L generalizing j with
    | nil => exact ⟨j, rfl⟩
    | cons l L ih => exact ih l
  have some_vote : ∃ k, fallback v = v k := by
    unfold fallback
    cases h : List.finRange n with
    | nil =>
      have hi : i ∈ List.finRange n := by simp
      simp [h] at hi
    | cons j L => exact fold L j
  obtain ⟨k, hk⟩ := some_vote
  exact List.length_pos_of_mem ((mem_covered v (fallback v) k).mpr (by simp [hk]))

theorem repair_dominates {n : ℕ} (v : Fin n → Space) (t : Space) :
    (covered v t).length ≤ (covered v (repair v t)).length := by
  unfold repair
  split
  · rw [‹(covered v t).length = 0›]
    exact Nat.zero_le _
  · exact le_rfl

theorem repair_contacts {n : ℕ} (v : Fin n → Space) (t : Space) :
    (contacts (source v) (target v) t).card ≤ (covered v (repair v t)).length := by
  rcases isolated v t with h | ⟨i,_,_,h⟩
  · rw [h, diagonal_card]
    exact repair_dominates v t
  · rw [h, Finset.card_singleton]
    unfold repair
    split
    · exact fallback_hit v i
    · omega

theorem repair_optimal {n : ℕ} (v : Fin n → Space) (t : Space)
    {J : Finset (Fin n × Fin n)} (hj : MatchingAt (source v) (target v) t J)
    (best : ∀ y K, MatchingAt (source v) (target v) y K → K.card ≤ J.card) (y : Space) :
    (covered v y).length ≤ (covered v (repair v t)).length := by
  obtain ⟨hp,hq⟩ := cloud_spacing v
  rw [← diagonal_card]
  exact (Finset.card_le_card (diagonal_subset v y)).trans
    ((best y _ (contacts_matching hp hq y)).trans
      ((Finset.card_le_card hj.subset).trans (repair_contacts v t)))

theorem repair_compute {X : Type} {n : X → ℕ} (v : (x : X) → Fin (n x) → Space)
    (t : X → Space) :
    Computes 1 t (tape (order n) v) (fun x => repair (v x) (t x)) := by
  let V := tape (order n) v
  let count (x : X) := ((covered (v x) (t x)).length : ℝ)
  let f (x : X) := fallback (v x)
  have hc : Computes 1 t V count := by
    let view := fun r : Σ x, Fin (n x) => (t r.1, v r.1 r.2)
    have i := Circuit.refl view
    exact (total (b := v) (order n) (order_all n)
      (fun x j => if dist (t x) (v x j) ≤ 1 then 1 else 0)
      ((i.fst.dist i.snd).le (Circuit.one view) |>.cond
        (Circuit.one view) (Circuit.zero view))).congr
      (fun x => weight_one (v x) (t x))
  have hf : Computes 1 t V f :=
    accumulate (b := v) (order n) (fun x (_ : Space) j => v x j) (Circuit.vzero t 3)
      (Circuit.refl (fun r : Σ x, Space × Fin (n x) => (t r.1, r.2.1, v r.1 r.2.2))).snd.snd
  let view (x : X) := (t x, f x, count x)
  have i := Circuit.refl view
  apply (hf.pair hc).after
  apply ((i.snd.snd.eq (Circuit.zero view)).cond i.snd.fst i.fst).congr
  intro x
  simp [view, f, count, repair]

theorem repair_flow {X : Type} {n : X → ℕ} (v : (x : X) → Fin (n x) → Space)
    (t : X → Space) :
    Flow 1 n (layout t (tape (order n) v))
      (fun x s => ⟨words (repair (v x) (t x)) ++ s, [],[],[]⟩) := by
  let z (x : X) := repair (v x) (t x)
  have hs := repair_compute v t
  have hd := labels z v (fun _ _ => false)
    (Circuit.bool (fun r : Σ x, Fin (n x) => (z r.1, v r.1 r.2)) false)
  exact Flow.seq (Flow.congr hs (by simp [len, order]) (fun _ _ => rfl) (fun _ _ => rfl))
    (hd.congr (fun _ => rfl) (fun _ _ => rfl) (by intros; simp [indices, z]))

end
end Lumii.Driver.Consensus
