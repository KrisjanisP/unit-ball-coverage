import Lumii.Driver.LocalCaps
import Lumii.Localize.Offsets

/-!
Only the targets need to be separated to bound the number of nearby
displacement labels. Each feasible triple can be rooted at all three labels.
-/

open Lumii.Driver.Consensus Lumii.SphereChart
namespace Lumii.Localize.Implicit
noncomputable section
open scoped Classical

variable {n : ℕ} (p q : Fin n → Space)

theorem pair_neighbours (hq : Separated q) (a : Space) :
    (Finset.univ.filter (fun e => dist a (shifts p q e) ≤ 2)).card ≤ 64 * n := by
  let N := Finset.univ.filter (fun e => dist a (shifts p q e) ≤ 2)
  have cover (e : N) : ∃ b, memberBin (shifts p q e - a) b := by
    apply bin_cover
    rw [← dist_eq_norm, dist_comm]
    exact (Finset.mem_filter.mp e.property).2
  choose b hb using cover
  let key : N → Fin n × Bin := fun e => (e.val.1, b e)
  have inj : Function.Injective key := by
    intro e f hef
    obtain ⟨hi, hbin⟩ := Prod.mk.inj hef
    refine Subtype.ext (Prod.ext hi ?_)
    by_contra hne
    have he := hb e
    rw [hbin] at he
    apply (hq _ _ hne).not_ge
    simpa only [shifts, hi, dist_sub_right] using bin_close he (hb f)
  have size := Fintype.card_le_of_injective key inj
  rw [Fintype.card_coe] at size
  simpa [Bin, Nat.mul_comm] using size

/-- Erasing the root leaves two distinct labels in its closed neighbourhood. -/
theorem rooted_triples {I : Type} [Fintype I] (v : I → Space) :
    3 * count v ≤
      ∑ i, ((Finset.univ.filter (fun j => dist (v i) (v j) ≤ 2)).card - 1).choose 2 := by
  let F := feasible v Finset.univ
  have incidences : 3 * count v = ∑ i, (F.filter (fun s => i ∈ s)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Nat.mul_comm]
    symm
    apply Finset.sum_const_nat
    intro s hs
    rw [Finset.sum_boole, Finset.filter_mem_eq_of_subset (Finset.subset_univ s), Nat.cast_id]
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
  rw [incidences]
  refine Finset.sum_le_sum fun i _ => ?_
  let N := Finset.univ.filter (fun j => dist (v i) (v j) ≤ 2)
  have hi : i ∈ N := by simp [N]
  rw [← Finset.card_erase_of_mem hi, ← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (fun s => s.erase i)
  · intro s hs
    obtain ⟨hF, his⟩ := Finset.mem_filter.mp hs
    obtain ⟨hc, x, hx⟩ := Finset.mem_filter.mp hF
    have hcard := (Finset.mem_powersetCard.mp hc).2
    refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem his, hcard]⟩
    intro j hj
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (dist_triangle_left (v i) (v j) x).trans ?_⟩⟩
    linarith only [hx i his, hx j hjs]
  · intro s hs t ht he
    have his := (Finset.mem_filter.mp hs).2
    have hit := (Finset.mem_filter.mp ht).2
    exact (Finset.insert_erase his).symm.trans
      ((congrArg (insert i) he).trans (Finset.insert_erase hit))

theorem pair_triples (hq : Separated q) :
    3 * count (shifts p q) ≤ n^2 * (64 * n - 1).choose 2 := by
  refine (rooted_triples (shifts p q)).trans ?_
  rw [show n^2 = (Finset.univ : Finset (Fin n × Fin n)).card by simp [sq], ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun e _ => ?_
  exact Nat.choose_le_choose 2 (Nat.sub_le_sub_right (pair_neighbours p q hq (shifts p q e)) 1)

theorem pair_count_64 (hq : Separated q) :
    count (shifts p q) ≤ n^2 * (64 * n)^2 := by
  refine (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans ((pair_triples p q hq).trans ?_)
  exact Nat.mul_le_mul_left _ ((Nat.choose_le_pow _ _).trans
    (Nat.pow_le_pow_left (Nat.sub_le _ _) _))

end
end Lumii.Localize.Implicit
