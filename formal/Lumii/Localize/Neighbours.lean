import Lumii.Localize.Box
import Lumii.ScoreBound.Sharp

/-!
Any label of a feasible set can serve as its root. The remaining labels
lie within distance two of the root, hence in a box of side four.
-/

open Lumii.ScoreBound
namespace Lumii.Localize
noncomputable section
open scoped Classical

theorem count_cap {I : Type} [Fintype I] {D K : ℕ} (hD : 2 ≤ D) (p : I → Point D)
    (hk : ∀ x, (captured p x).card ≤ K) :
    count p ≤ Fintype.card I * (((4 * D + 1) ^ D * K) ^ (D - 1)) := by
  let neighbours (i : I) := Finset.univ.filter (fun j => dist (p i) (p j) ≤ 2)
  have size (i : I) : (neighbours i).card ≤ (4 * D + 1) ^ D * K := by
    apply box_size hD p
    · intro k
      refine ⟨p i k - 2, fun j hj => ?_⟩
      have h := (PiLp.dist_apply_le (p i) (p j) k).trans (Finset.mem_filter.mp hj).2
      rw [Real.dist_eq, abs_le] at h
      constructor <;> linarith
    · intro x
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
        (hk x)
  let rooted (i : I) := ((neighbours i).powersetCard (D - 1)).image (insert i)
  have cover : feasible p Finset.univ ⊆ Finset.univ.biUnion rooted := by
    intro S hS
    obtain ⟨hc, x, hx⟩ := Finset.mem_filter.mp hS
    have hd := (Finset.mem_powersetCard.mp hc).2
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨S.erase i, Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem hi, hd]⟩,
        Finset.insert_erase hi⟩⟩
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (dist_triangle_left (p i) (p j) x).trans ?_⟩
    linarith [hx i hi, hx j (Finset.mem_of_mem_erase hj)]
  refine (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans ?_)
  rw [← Finset.card_univ, ← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i _
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_powersetCard]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (size i) _)

end
end Lumii.Localize
