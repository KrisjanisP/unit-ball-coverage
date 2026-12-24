import Lumii.Facet.Components

/-! Direct count for Chazelle-Lee, Lemma 9. The ordered indices are all F-edge
occurrences in one traversal, not distinct disks or just the essential edges.
The map `c` gives their supporting unit disk centres and may repeat values. -/

namespace Lumii.Facet

open Lumii.SphereChart MeasureTheory Metric
open scoped Classical

/-- Disjoint open unit balls about the centres fit in the radius-four ball. -/
theorem at_most_sixteen {ι : Type} [Fintype ι] (p : ι → Plane) (a : Plane)
    (h : ∀ i, dist (p i) a ≤ 3) (hd : ∀ i j, i ≠ j → 2 < dist (p i) (p j)) :
    Fintype.card ι ≤ 16 := by
  have hdis : Pairwise (Function.onFun Disjoint (fun i => ball (p i) 1)) := by
    intro i j hij
    exact ball_disjoint_ball (by linarith only [hd i j hij])
  have hsub : (⋃ i, ball (p i) 1) ⊆ ball a 4 := by
    apply Set.iUnion_subset
    intro i
    exact ball_subset_ball' (by linarith only [h i])
  have area := measure_mono (μ := volume) hsub
  rw [measure_iUnion hdis (fun _ => measurableSet_ball), tsum_fintype] at area
  simp only [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_ofNat] at area
  rw [ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_ne_zero_iff.mpr Real.pi_pos)
    ENNReal.ofReal_ne_top] at area
  norm_num at area
  exact_mod_cast area

variable {ι : Type} [LinearOrder ι]

/-- There is an F-edge on each side, not necessarily adjacent. -/
def Essential (i : ι) : Prop := (∃ j, j < i) ∧ (∃ k, i < k)

/-- No earlier and later pair both meet this support. Tangency counts as meeting. -/
def Unbracketed (c : ι → Plane) (i : ι) : Prop :=
  ∀ j k, j < i → i < k → 2 < dist (c i) (c j) ∨ 2 < dist (c i) (c k)

/-- Looseness is evaluated in the full order, even when only some arcs are visited. -/
def Loose (c : ι → Plane) (i : ι) : Prop :=
  Essential i ∧ Unbracketed c i

variable [Fintype ι]

/-- Unbracketed occurrences belong to the union of two separated families. An occurrence
meeting no other support can belong to both. -/
theorem unbracketed_bound_of_packing (c : ι → Plane) (k : ℕ)
    (hpack : ∀ s : Finset ι, (∀ i j : s, i ≠ j → 2 < dist (c i) (c j)) → s.card ≤ k) :
    (Finset.univ.filter (Unbracketed c)).card ≤ 2 * k := by
  let left := Finset.univ.filter fun i => ∀ j, j < i → 2 < dist (c i) (c j)
  let right := Finset.univ.filter fun i => ∀ j, i < j → 2 < dist (c i) (c j)
  have cover : Finset.univ.filter (Unbracketed c) ⊆ left ∪ right := by
    intro i hi
    have hu := (Finset.mem_filter.mp hi).2
    apply Finset.mem_union.mpr
    by_cases h : ∀ j, j < i → 2 < dist (c i) (c j)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · obtain ⟨j, hj⟩ := not_forall.mp h
      obtain ⟨hji, hnear⟩ := not_imp.mp hj
      refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun l hil => ?_⟩)
      exact (hu j l hji hil).resolve_left hnear
  have hl : left.card ≤ k := by
    apply hpack
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · rw [dist_comm]
      exact (Finset.mem_filter.mp j.property).2 i h
    · exact (Finset.mem_filter.mp i.property).2 j h
  have hr : right.card ≤ k := by
    apply hpack
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (Finset.mem_filter.mp i.property).2 j h
    · rw [dist_comm]
      exact (Finset.mem_filter.mp j.property).2 i h
  rw [two_mul]
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (add_le_add hl hr))

theorem loose_bound_of_packing (c : ι → Plane) (k : ℕ)
    (hpack : ∀ s : Finset ι, (∀ i j : s, i ≠ j → 2 < dist (c i) (c j)) → s.card ≤ k) :
    (Finset.univ.filter (Loose c)).card ≤ 2 * k := by
  refine le_trans (Finset.card_le_card ?_) (unbracketed_bound_of_packing c k hpack)
  intro i hi
  obtain ⟨hi', _, hu⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi', hu⟩

omit [Fintype ι] in
/-- A visited arc needs only one witness, for instance its initial point even if
the terminal arc reaches distance two. Restricting to `s` preserves the absence
of a bracketing pair but can destroy essentiality. -/
theorem visited_bound (c : ι → Plane) (a : Plane) (s : Finset ι)
    (h : ∀ i ∈ s, ∃ x, dist x (c i) = 1 ∧ dist x a < 2) :
    (s.filter (Loose c)).card ≤ 32 := by
  let p : s → Plane := fun i => c i
  calc
    _ = (s.attach.filter fun i : s => Loose c i).card := by
      rw [Finset.filter_attach (Loose c) s, Finset.card_map, Finset.card_attach]
    _ ≤ (Finset.univ.filter (Unbracketed p)).card := by
      apply Finset.card_le_card
      intro i hi
      have hu := (Finset.mem_filter.mp hi).2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j k hj hk => hu j k hj hk⟩
    _ ≤ 32 := by
      apply unbracketed_bound_of_packing p 16
      intro t hd
      rw [← Fintype.card_coe]
      refine at_most_sixteen (fun i : t => p i) a ?_ hd
      intro i
      obtain ⟨x, hx, ha⟩ := h i.val i.val.property
      refine (dist_triangle (p i) x a).trans ?_
      rw [dist_comm (p i) x]
      change dist x (c i.val) + dist x a ≤ 3
      linarith only [hx, ha]

/-- Sum over launches assuming distinct slots and witnesses only on the visited
occurrences of each launch. These hypotheses do not specify a traversal algorithm. -/
theorem total_visited_bound {J : Type} [Fintype J] {n : ℕ}
    (launch : J → Fin n × Bool) (hinj : Function.Injective launch)
    {I : J → Type} [∀ j, LinearOrder (I j)]
    (c : ∀ j, I j → Plane) (a : J → Plane) (s : ∀ j, Finset (I j))
    (h : ∀ j, ∀ i ∈ s j, ∃ x, dist x (c j i) = 1 ∧ dist x (a j) < 2) :
    ∑ j, ((s j).filter (Loose (c j))).card ≤ 64 * n := by
  have hj := Fintype.card_le_of_injective launch hinj
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hj
  refine le_trans (Finset.sum_le_card_nsmul _ _ 32 fun j _ =>
    visited_bound (c j) (a j) (s j) (h j)) ?_
  rw [Finset.card_univ, smul_eq_mul]
  omega

/-- A bounded traversal supplies a point on each supporting circle within
distance two of its start `a`. -/
theorem loose_bound (c : ι → Plane) (a : Plane)
    (h : ∀ i, ∃ x, dist x (c i) = 1 ∧ dist x a < 2) :
    (Finset.univ.filter (Loose c)).card ≤ 32 :=
  visited_bound c a Finset.univ (fun i _ => h i)

/-- Sharper count when all centres lie in a common closed radius-two disk. -/
theorem loose_bound_common (c : ι → Plane) (a : Plane)
    (h : ∀ i, dist (c i) a ≤ 2) :
    (Finset.univ.filter (Loose c)).card ≤ 10 := by
  apply loose_bound_of_packing c 5
  intro s hd
  rw [← Fintype.card_coe]
  apply at_most_five (fun i : s => c i - a)
  · intro i
    rw [← dist_eq_norm]
    exact h i
  · intro i j hij
    rw [dist_sub_right]
    exact hd i j hij

end Lumii.Facet
