import Lumii.Localize.NearMenu
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Set.Card.Arithmetic

/-!
Group shallow menu points by a label in their support missed by the query.
Within each group, removing this common label leaves skew set pairs when
the points are listed in nondecreasing distance from the query.
-/

namespace Lumii.Localize.Nearest

noncomputable section

variable {E ι : Type} [NormedAddCommGroup E] [Fintype ι]

def misses (p : ι → E) (r : ι → ℝ) (x : E) : Finset ι :=
  Finset.univ.filter fun i => r i < dist x (p i)

private theorem sorted_enum (s : E) {S : Set E} (hS : S.Finite) :
    ∃ e : Fin S.ncard ≃ S, Monotone fun i => dist s (e i).val := by
  let _ := hS.to_subtype
  let e : Fin S.ncard ≃ S := (Finite.equivFin S).symm
  let f := fun i => dist s (e i).val
  exact ⟨(Tuple.sort f).trans e, Tuple.monotone_sort f⟩

private theorem hits_of_disjoint {p : ι → E} {r : ι → ℝ} {x : E} {J : Finset ι}
    (h : Disjoint (misses p r x) J) : x ∈ lens p r J := by
  intro i hi
  exact le_of_not_gt fun hlt =>
    Finset.disjoint_left.mp h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩) hi

variable [InnerProductSpace ℝ E]

def shallow (p : ι → E) (r : ι → ℝ) (s : E) (b : ℕ) : Set E :=
  {x | x ∈ menu p r s Finset.univ ∧ (misses p r x).card ≤ b}

theorem shallow_finite (p : ι → E) (r : ι → ℝ) (s : E) (b : ℕ) :
    (shallow p r s b).Finite :=
  (menu_finite p r s Finset.univ).subset fun _ hx => hx.1

theorem shallow_bound (p : ι → E) (r : ι → ℝ) (s : E) (b : ℕ)
    (hskew : ∀ {α : Type} [LinearOrder α] [Fintype α] (b d : ℕ) (A B : α → Finset ι),
      (∀ i, (A i).card ≤ b) → (∀ i, (B i).card ≤ d) →
      (∀ i, Disjoint (A i) (B i)) →
      (∀ i j, i < j → ¬ Disjoint (A i) (B j)) → Fintype.card α ≤ (b + d).choose d) :
    (shallow p r s b).ncard ≤ 1 + (misses p r s).card *
      (b + (Module.finrank ℝ E - 1)).choose (Module.finrank ℝ E - 1) := by
  classical
  let G (a : ι) := {x ∈ shallow p r s b | ∃ J, a ∈ J ∧ Support p r s x J}
  have hfin (a : ι) : (G a).Finite :=
    (shallow_finite p r s b).subset fun _ hx => hx.1
  let d := Module.finrank ℝ E - 1
  have hgroup (a : ι) : (G a).ncard ≤ (b + d).choose d := by
    obtain ⟨e, he⟩ := sorted_enum s (hfin a)
    choose J ha hs using fun i => (e i).property.2
    have hc (i) : Closest s (e i).val (lens p r (J i)) := (hs i).2.2.2.2.2
    rw [← Fintype.card_fin (G a).ncard]
    refine hskew b d (fun i => misses p r (e i).val) (fun i => (J i).erase a)
      (fun i => (e i).property.1.2) ?_ ?_ ?_
    · intro i
      rw [Finset.card_erase_of_mem (ha i)]
      exact Nat.sub_le_sub_right (hs i).2.1 1
    · intro i
      apply Finset.disjoint_left.mpr
      intro k hk hmem
      exact (not_lt_of_ge ((hc i).1 k (Finset.mem_erase.mp hmem).2))
        (Finset.mem_filter.mp hk).2
    · intro i j hij hdis
      -- Even in a tie, membership in the later lens would force equality.
      apply hij.ne
      apply e.injective
      apply Subtype.ext
      apply (hc j).2 (e i).val _ (he hij.le)
      intro k hk
      by_cases hka : k = a
      · subst k
        exact (hc i).1 a (ha i)
      exact hits_of_disjoint hdis k (Finset.mem_erase.mpr ⟨hka, hk⟩)
  let M := misses p r s
  have hcover : shallow p r s b ⊆ {s} ∪ ⋃ a ∈ M, G a := by
    intro x hx
    rcases hx.1 with h | ⟨J, _, hJ⟩
    · exact Or.inl h
    obtain ⟨a, ha, hmiss⟩ := hJ.2.2.2.2.1
    exact Or.inr (Set.mem_iUnion₂.mpr
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hmiss⟩, hx, J, ha, hJ⟩)
  have hU : (⋃ a ∈ M, G a).Finite := M.finite_toSet.biUnion fun a _ => hfin a
  apply (Set.ncard_le_ncard hcover ((Set.finite_singleton s).union hU)).trans
  apply (Set.ncard_union_le _ _).trans
  rw [Set.ncard_singleton]
  apply Nat.add_le_add_left
  apply (M.set_ncard_biUnion_le G).trans
  exact M.sum_le_card_nsmul _ _ fun a _ => hgroup a

end

end Lumii.Localize.Nearest
