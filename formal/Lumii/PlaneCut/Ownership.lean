import Lumii.PlaneCut.Visit

/-!
The owners of the root interior are all newly drawn features and the
open leaves. Use lists, so disjointness rules out duplicate visits to
the same nonempty set even if its identifier were repeated.
-/

open Set Lumii.SphereChart

namespace Lumii.PlaneCut
noncomputable section

variable {ι : Type*} {P : Plan ι} {i c : ι} {n : ℕ}

theorem Split.sub (h : Split P i) (hc : c ∈ P.children i) : P.cell c ⊆ P.cell i :=
  fun _ hx => (h.cover _).mpr (Or.inr ⟨c, hc, hx⟩)

theorem Split.siblings (h : Split P i) :
    (P.children i).Pairwise fun a b => Disjoint (P.cell a) (P.cell b) :=
  List.pairwise_map.mp (List.pairwise_append.mp h.separate).2.1

def Plan.owners (P : Plan ι) : ℕ → ι → List (Set Plane)
  | 0, i => [P.cell i]
  | n+1, i => (P.cuts i).map Feature.region ++ (P.children i).flatMap (P.owners n)

theorem owner_partition (h : Ready P n i) :
    (∀ x, x ∈ P.cell i ↔ ∃ U ∈ P.owners n i, x ∈ U) ∧
      (P.owners n i).Pairwise Disjoint := by
  induction n generalizing i with
  | zero => simp [Plan.owners]
  | succ n ih =>
    obtain ⟨split, ready⟩ := h
    have sub : ∀ a ∈ P.children i, ∀ U ∈ P.owners n a, U ⊆ P.cell a :=
      fun a ha U hu x hx => ((ih (ready a ha)).1 x).mpr ⟨U, hu, hx⟩
    rw [Plan.owners]
    constructor
    · intro x
      rw [split.cover]
      constructor
      · rintro (⟨a, ha, hx⟩ | ⟨c, hc, hx⟩)
        · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem ha), hx⟩
        · obtain ⟨U, hu, hxu⟩ := ((ih (ready c hc)).1 x).mp hx
          exact ⟨U, List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hu⟩), hxu⟩
      · rintro ⟨U, hu, hx⟩
        rcases List.mem_append.mp hu with hm | hm
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
          exact Or.inl ⟨a, ha, hx⟩
        · obtain ⟨c, hc, hcu⟩ := List.mem_flatMap.mp hm
          exact Or.inr ⟨c, hc, sub c hc U hcu hx⟩
    · obtain ⟨hs, _, cross⟩ := List.pairwise_append.mp split.separate
      refine List.pairwise_append.mpr ⟨hs, List.pairwise_flatMap.mpr
        ⟨fun a ha => (ih (ready a ha)).2, ?_⟩, ?_⟩
      · exact split.siblings.imp_of_mem fun {a b} ha hb hd U hu V hv =>
          hd.mono (sub a ha U hu) (sub b hb V hv)
      · intro U hu V hv
        obtain ⟨c, hc, hcv⟩ := List.mem_flatMap.mp hv
        exact (cross U hu _ (List.mem_map_of_mem hc)).mono_right (sub c hc V hcv)

/-- Accounting only: the depth-first traversal never materializes a level. -/
def Plan.level (P : Plan ι) (root : ι) : ℕ → List ι
  | 0 => [root]
  | j+1 => (P.level root j).flatMap P.children

variable {root : ι} {J j : ℕ}

theorem ready_level (h : Ready P J root) (hj : j ≤ J) (hi : i ∈ P.level root j) :
    Ready P (J-j) i := by
  induction j generalizing i with
  | zero =>
    simp only [Plan.level, List.mem_singleton] at hi
    simpa [hi] using h
  | succ j ih =>
    obtain ⟨a, ha, hi⟩ := List.mem_flatMap.mp hi
    have hr := ih (by omega) ha
    rw [show J-j = J-(j+1)+1 by omega, Ready] at hr
    exact hr.2 i hi

theorem split_level (h : Ready P J root) (hj : j < J) (hi : i ∈ P.level root j) :
    Split P i := by
  have hr := ready_level h hj.le hi
  rw [show J-j = J-(j+1)+1 by omega, Ready] at hr
  exact hr.1

theorem level_disjoint (h : Ready P J root) (hj : j ≤ J) :
    (P.level root j).Pairwise (fun a b => Disjoint (P.cell a) (P.cell b)) ∧
      (P.level root j).Nodup := by
  induction j with
  | zero => simp [Plan.level]
  | succ j ih =>
    have sp : ∀ a ∈ P.level root j, Split P a := fun _ ha => split_level h hj ha
    have hd : (P.level root (j+1)).Pairwise (fun a b => Disjoint (P.cell a) (P.cell b)) := by
      rw [Plan.level, List.pairwise_flatMap]
      exact ⟨fun a ha => (sp a ha).siblings,
        (ih (by omega)).1.imp_of_mem fun {a b} ha hb hab _ hx _ hy =>
          hab.mono ((sp a ha).sub hx) ((sp b hb).sub hy)⟩
    refine ⟨hd, hd.imp_of_mem ?_⟩
    intro a b ha _ hab he
    subst b
    obtain ⟨p, hp, hap⟩ := List.mem_flatMap.mp ha
    have hz := ((sp p hp).child a hap).2.2
    exact Set.disjoint_left.mp hab hz hz

/-- A recursive sum of the charges of the actual invocations of `visit`. -/
def Plan.dfsWork (P : Plan ι) (cost : ι → ℝ) : ℕ → ι → ℝ
  | 0, i => cost i
  | n+1, i => cost i + ((P.children i).map (P.dfsWork cost n)).sum

private theorem sum_expansion (P : Plan ι) (cost : ι → ℝ) (L : List ι) (n : ℕ) :
    (L.map (P.dfsWork cost (n+1))).sum =
      (L.map cost).sum + ((L.flatMap P.children).map (P.dfsWork cost n)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, Plan.dfsWork, ih]
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons, List.sum_append]
    ring

theorem dfsWork_eq_levels (P : Plan ι) (root : ι) (cost : ι → ℝ) (J : ℕ) :
    P.dfsWork cost J root =
      ∑ j ∈ Finset.range (J+1), ((P.level root j).map cost).sum := by
  have aux (n j : ℕ) :
      ((P.level root j).map (P.dfsWork cost n)).sum =
        ∑ l ∈ Finset.range (n+1), ((P.level root (j+l)).map cost).sum := by
    induction n generalizing j with
    | zero => simp [show P.dfsWork cost 0 = cost by funext; rfl]
    | succ n ih =>
      rw [sum_expansion, ← Plan.level, ih]
      conv_rhs => rw [Finset.sum_range_succ']
      rw [Nat.add_zero, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [show j+1+l = j+(l+1) by omega]
  simpa [Plan.level] using aux J 0

end
end Lumii.PlaneCut
