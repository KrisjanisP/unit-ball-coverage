import Lumii.Localize.Core
import Lumii.Driver.Isolated

/-! A crossed displacement may be covered alone, but never belongs to a
coverable triple. The remaining triples retain the original vote labels. -/

namespace Lumii.Localize
open Lumii.Driver.Consensus Lumii.SphereChart
open scoped Classical

private theorem feasible_map_iff {I J : Type} [Fintype I] [Fintype J]
    (p : I → Space) (q : J → Space) (e : I ↪ J) (he : ∀ i, q (e i) = p i)
    (s : Finset I) :
    s.map e ∈ feasible q Finset.univ ↔ s ∈ feasible p Finset.univ := by
  simp [feasible, Finset.mem_powersetCard, he]

theorem diagonal_count {n : ℕ} (v : Fin n → Space) :
    count (shifts (source v) (target v)) = count v := by
  let d : Fin n ↪ Fin n × Fin n := ⟨fun i => (i,i), fun _ _ h => congrArg Prod.fst h⟩
  have hd (i : Fin n) : shifts (source v) (target v) (d i) = v i := by
    change source v i + v i - source v i = v i
    abel
  have hm := feasible_map_iff v _ d hd
  symm
  refine Finset.card_bij (fun s _ => s.map d) (fun s hs => (hm s).mpr hs)
    (fun _ _ _ _ h => Finset.map_injective d h) ?_
  intro t ht
  obtain ⟨ht₃, x, hx⟩ := Finset.mem_filter.mp ht
  have hsub : t ⊆ contacts (source v) (target v) x :=
    fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx e he⟩
  rcases isolated v x with h | ⟨i, j, _, h⟩
  · rw [h] at hsub
    have hproj : (t.image Prod.fst).map d = t := by
      rw [Finset.map_eq_image, Finset.image_image]
      refine (Finset.image_congr ?_).trans Finset.image_id'
      intro e he
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hsub he)
      rfl
    exact ⟨_, (hm _).mp (hproj.symm ▸ ht), hproj⟩
  · have hle := Finset.card_le_card hsub
    rw [h, Finset.card_singleton, (Finset.mem_powersetCard.mp ht₃).2] at hle
    exact absurd hle (by decide)

theorem diagonal_reorder {n : ℕ} (v : Fin n → Space) (σ τ : Equiv.Perm (Fin n)) :
    count (shifts (source v ∘ σ) (target v ∘ τ)) = count v := by
  refine Eq.trans ?_ (diagonal_count v)
  let e := Equiv.prodCongr σ τ
  apply Finset.card_equiv e.finsetCongr
  intro s
  exact (feasible_map_iff (shifts (source v ∘ σ) (target v ∘ τ))
    (shifts (source v) (target v)) e.toEmbedding (fun _ => rfl) s).symm

theorem encoded_budget {n : ℕ} (v : Fin n → Space) :
    count (shifts (source v) (target v)) ≤ n.choose 3 := by
  rw [diagonal_count, count, feasible]
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end Lumii.Localize
