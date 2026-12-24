import Lumii.Localize.Windows
import Lumii.Localize.Box
import Lumii.Localize.Search

/-!
Every nonempty set covered by a closed unit ball survives in some leaf.
We count leaf positions, not distinct lists: a label can occur in at most
two children per coordinate, and each feasible set can be charged to any
one of its labels.
-/

open Lumii.ScoreBound
namespace Lumii.Localize
noncomputable section
open scoped Classical

variable {I : Type} {D : ℕ}

theorem family_cover_span (p : I → Point D) (L : List I) (S : Finset I) (hne : S.Nonempty)
    (hsub : ∀ i ∈ S, i ∈ L) (span : ∀ j, ∀ a ∈ S, ∀ b ∈ S, p a j ≤ p b j + 2) :
    ∃ X ∈ family p L, ∀ i ∈ S, i ∈ X := by
  unfold family
  generalize List.finRange D = J
  induction J generalizing L with
  | nil => exact ⟨L, List.mem_singleton.mpr rfl, hsub⟩
  | cons j J ih =>
    obtain ⟨Y, hY, hSY⟩ := strips_cover (fun i => p i j) L S hne hsub (span j)
    obtain ⟨X, hX, hSX⟩ := ih Y hSY
    exact ⟨X, List.mem_flatMap.mpr ⟨Y, hY, hX⟩, hSX⟩

theorem family_cover (p : I → Point D) (L : List I) (S : Finset I) (hne : S.Nonempty)
    (hsub : ∀ i ∈ S, i ∈ L) (x : Point D) (hx : ∀ i ∈ S, dist x (p i) ≤ 1) :
    ∃ X ∈ family p L, ∀ i ∈ S, i ∈ X := by
  refine family_cover_span p L S hne hsub fun j a ha b hb => ?_
  have h := PiLp.dist_apply_le (p a) (p b) j
  rw [Real.dist_eq] at h
  have ht := dist_triangle_left (p a) (p b) x
  linarith [(abs_le.mp h).2, hx a ha, hx b hb]

private theorem leaves_mem (p : I → Point D) (J : List (Fin D)) (L : List I)
    {X : List I} (hX : X ∈ leaves p J L) :
    X ⊆ L ∧ (L.Nodup → X.Nodup) ∧ (L ≠ [] ∨ J ≠ [] → X ≠ []) ∧
      ∀ j ∈ J, ∃ a : ℝ, ∀ i ∈ X, a ≤ p i j ∧ p i j ≤ a + 4 := by
  induction J generalizing L with
  | nil =>
    rw [leaves, List.mem_singleton] at hX
    subst X
    simp
  | cons j J ih =>
    rw [leaves, List.mem_flatMap] at hX
    obtain ⟨Y, hY, hXY⟩ := hX
    obtain ⟨hs, hn, hne, hb⟩ := ih Y hXY
    obtain ⟨hy, _, a, ha⟩ := strips_mem _ _ hY
    refine ⟨List.Subset.trans hs (strips_subset _ _ hY), fun h => hn (strips_nodup _ _ h hY),
      fun _ => hne (.inl hy), fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨a, fun i hi => ha i (hs hi)⟩
    · exact hb k hk

theorem family_nodup (p : I → Point D) (L : List I) (hn : L.Nodup)
    {X : List I} (hX : X ∈ family p L) : X.Nodup :=
  (leaves_mem p (List.finRange D) L hX).2.1 hn

theorem family_box (hD : 2 ≤ D) (p : I → Point D) (L : List I)
    {X : List I} (hX : X ∈ family p L) : X.toFinset.Nonempty ∧ boxed p X.toFinset := by
  obtain ⟨_, _, hne, hb⟩ := leaves_mem p (List.finRange D) L hX
  have hj : List.finRange D ≠ [] := List.length_pos_iff.mp (by rw [List.length_finRange]; omega)
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil X (hne (.inr hj))
  refine ⟨⟨i, List.mem_toFinset.mpr hi⟩, fun j => ?_⟩
  obtain ⟨a, ha⟩ := hb j (List.mem_finRange j)
  exact ⟨a, fun k hk => ha k (List.mem_toFinset.mp hk)⟩

private theorem leaves_multiplicity [DecidableEq I] (p : I → Point D)
    (J : List (Fin D)) (L : List I) (i : I) :
    ((leaves p J L).filter (fun X => decide (i ∈ X))).length ≤ 2 ^ J.length := by
  induction J generalizing L with
  | nil => exact (List.length_filter_le _ [L]).trans (by simp)
  | cons j J ih =>
    let U := strips (fun a => p a j) L
    let f := fun X : List I => decide (i ∈ X)
    have step (Y : List I) :
        ((leaves p J Y).filter f).length ≤ if f Y then 2 ^ J.length else 0 := by
      split
      · exact ih Y
      · rename_i h
        have he : (leaves p J Y).filter f = [] := by
          refine List.filter_eq_nil_iff.mpr fun X hX hi => h ?_
          exact decide_eq_true ((leaves_mem p J Y hX).1 (of_decide_eq_true hi))
        rw [he]
        exact le_rfl
    have total (V : List (List I)) :
        (V.map (fun Y => if f Y then 2 ^ J.length else 0)).sum =
          2 ^ J.length * (V.filter f).length := by
      induction V with
      | nil => simp
      | cons Y V h => cases he : f Y <;> simp [he, h, Nat.mul_add, Nat.add_comm]
    rw [leaves, List.filter_flatMap, List.length_flatMap, List.length_cons, pow_succ]
    refine (List.sum_le_sum (l := U) (fun Y _ => step Y)).trans ?_
    rw [total]
    exact Nat.mul_le_mul_left _ (strips_multiplicity _ _ i)

theorem family_multiplicity [DecidableEq I] (p : I → Point D) (L : List I) (i : I) :
    ((family p L).filter (fun X => decide (i ∈ X))).length ≤ 2 ^ D := by
  simpa only [family, List.length_finRange] using leaves_multiplicity p (List.finRange D) L i

/- Count incidences with labels or feasible sets in either order. -/
private theorem sum_card_eq {A : Type} [DecidableEq A] (U : List (List I))
    (s : List I → Finset A) (g : Finset A) (hs : ∀ X, s X ⊆ g) :
    (U.map (fun X => (s X).card)).sum =
      ∑ a ∈ g, (U.filter (fun X => decide (a ∈ s X))).length := by
  induction U with
  | nil => simp
  | cons Y U ih =>
    have step (a : A) :
        ((Y :: U).filter (fun X => decide (a ∈ s X))).length =
          (if a ∈ s Y then 1 else 0) + (U.filter (fun X => decide (a ∈ s X))).length := by
      by_cases h : a ∈ s Y <;> simp [h, Nat.add_comm]
    simp only [List.map_cons, List.sum_cons, ih, step, Finset.sum_add_distrib,
      Finset.sum_boole, Finset.filter_mem_eq_of_subset (hs Y), Nat.cast_id]

private theorem sum_card_upper {A : Type} [DecidableEq A] (p : I → Point D)
    (L : List I) (s : List I → Finset A) (g : Finset A) (hs : ∀ X, s X ⊆ g)
    (charge : ∀ a ∈ g, ∃ i : I, ∀ X, a ∈ s X → i ∈ X) :
    ((family p L).map (fun X => (s X).card)).sum ≤ 2 ^ D * g.card := by
  rw [sum_card_eq _ s g hs, mul_comm, ← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro a ha
  obtain ⟨i, hi⟩ := charge a ha
  let f := fun X : List I => decide (i ∈ X)
  let V := (family p L).filter (fun X => decide (a ∈ s X))
  have hV : V.filter f = V := List.filter_eq_self.mpr fun X hX =>
    decide_eq_true (hi X (of_decide_eq_true (List.mem_filter.mp hX).2))
  have hv : V.Sublist (family p L) := List.filter_sublist
  have h := (hv.filter f).length_le
  rw [hV] at h
  exact h.trans (family_multiplicity p L i)

private theorem sum_card_lower {A : Type} [DecidableEq A] (U : List (List I))
    (s : List I → Finset A) (g : Finset A) (hs : ∀ X, s X ⊆ g)
    (cover : ∀ a ∈ g, ∃ X ∈ U, a ∈ s X) (size : ∀ X, (s X).card ≤ X.length ^ D) :
    g.card ≤ mass D U := by
  refine le_trans ?_ (List.sum_le_sum (l := U) (fun X _ => size X))
  rw [sum_card_eq _ s g hs, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun a ha => List.length_filter_pos_iff.mpr ?_
  obtain ⟨X, hX, h⟩ := cover a ha
  exact ⟨X, hX, decide_eq_true h⟩

private theorem feasible_sub [Fintype I] (p : I → Point D) (X : List I) :
    feasible p X.toFinset ⊆ feasible p Finset.univ := by
  intro S hS
  obtain ⟨hc, hx⟩ := Finset.mem_filter.mp hS
  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hc).2⟩, hx⟩

private theorem feasible_nonempty (hD : 2 ≤ D) (p : I → Point D) {s S : Finset I}
    (hS : S ∈ feasible p s) : S.Nonempty := by
  have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  exact Finset.card_pos.mp (by omega)

/-- The ordering keys and the sites scored by the solver can differ.
Only the latter enter the budget for coverable subsets. -/
theorem bill_by_boxes (side D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℕ, 0 < C ∧ ∀ {I : Type} [Fintype I] (p q : I → Point D) (L : List I),
      L.Nodup → (∀ X ∈ family q L, boxedSide side p X.toFinset) →
        bill D (family q L) ≤ C * (Fintype.card I + count p) := by
  obtain ⟨C, hC, bound⟩ := wide_bound side D hD
  refine ⟨C * 2 ^ D, by positivity, ?_⟩
  intro I _ p q L hn hb
  have local_bound (X : List I) (hX : X ∈ family q L) :
      (X.length + 1) ^ D ≤ C * (X.toFinset.card + (feasible p X.toFinset).card) := by
    rw [← List.toFinset_card_of_nodup (family_nodup q L hn hX)]
    exact bound p X.toFinset (family_box hD q L hX).1 (hb X hX)
  refine (List.sum_le_sum local_bound).trans ?_
  rw [List.sum_map_mul_left, List.sum_map_add, mul_assoc, Nat.mul_add (2 ^ D)]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add
  · rw [← Finset.card_univ]
    exact sum_card_upper q L List.toFinset Finset.univ (fun _ => Finset.subset_univ _)
      (fun i _ => ⟨i, fun _ hi => List.mem_toFinset.mp hi⟩)
  · refine sum_card_upper q L (fun X => feasible p X.toFinset) (feasible p Finset.univ)
      (feasible_sub p) ?_
    intro S hS
    obtain ⟨i, hi⟩ := feasible_nonempty hD p hS
    refine ⟨i, fun X hX => List.mem_toFinset.mp ?_⟩
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hX).1).1 hi

theorem family_bound (D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℕ, 0 < C ∧ ∀ {I : Type} [Fintype I] (p : I → Point D) (L : List I),
      L.Nodup → bill D (family p L) ≤ C * (Fintype.card I + count p) := by
  obtain ⟨C,hC,h⟩ := bill_by_boxes 4 D hD
  refine ⟨C,hC,fun p L hn => h p p L hn (fun X hX => ?_)⟩
  simpa only [boxedSide, Nat.cast_ofNat, boxed] using (family_box hD p L hX).2

theorem mass_lower (hD : 2 ≤ D) [Fintype I] (p : I → Point D) (L : List I)
    (hall : ∀ i, i ∈ L) : Fintype.card I + count p ≤ 2 * mass D (family p L) := by
  rw [two_mul, ← Finset.card_univ]
  apply Nat.add_le_add
  · refine sum_card_lower _ List.toFinset Finset.univ (fun _ => Finset.subset_univ _) ?_
      (fun X => X.toFinset_card_le.trans (Nat.le_self_pow (by omega) _))
    intro i _
    obtain ⟨X, hX, hi⟩ := family_cover p L {i} (Finset.singleton_nonempty i)
      (fun j _ => hall j) (p i) (by simp)
    exact ⟨X, hX, List.mem_toFinset.mpr (hi i (Finset.mem_singleton_self _))⟩
  · refine sum_card_lower _ (fun X => feasible p X.toFinset) (feasible p Finset.univ)
      (feasible_sub p) ?_ ?_
    · intro S hS
      obtain ⟨hc, x, hx⟩ := Finset.mem_filter.mp hS
      obtain ⟨X, hX, hs⟩ := family_cover p L S (feasible_nonempty hD p hS)
        (fun i _ => hall i) x hx
      exact ⟨X, hX, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨fun i hi => List.mem_toFinset.mpr (hs i hi), (Finset.mem_powersetCard.mp hc).2⟩, x, hx⟩⟩
    · intro X
      refine (Finset.card_le_card (Finset.filter_subset _ (X.toFinset.powersetCard D))).trans ?_
      rw [Finset.card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left X.toFinset_card_le D)

end
end Lumii.Localize
