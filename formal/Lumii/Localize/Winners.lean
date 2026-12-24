import Lumii.Localize.Search

/-!
A leaf counts each of its captured labels once. Its score can underestimate
the global score at its witness, but a leaf containing every label captured
by a competing centre counts that centre's full score.
-/

open Lumii.ScoreBound Lumii.Driver Lumii.PlaneCut Lumii.Reduction

namespace Lumii.Localize
open scoped Classical

variable {I : Type} [Fintype I]

private theorem probe_spec (d : ℕ) (p : I → Point (d+2)) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (X : List I) (hn : X.Nodup) :
    let z := probe d p w X
    z.2 ≤ prize (captured p z.1) w ∧
      ∀ y, (∀ i ∈ captured p y, i ∈ X) → prize (captured p y) w ≤ z.2 := by
  have eq (x : Point (d+2)) :
      balls (p ∘ X.get) (fun _ => 1) (fun _ => true) (w ∘ X.get) x =
        prize ((captured p x).filter (· ∈ X)) w := by
    calc
      _ = prize (captured (p ∘ X.get) x) (w ∘ X.get) := by
        simp [prize,captured,Finset.sum_filter,balls,ballHit]
      _ = _ := by
        refine Finset.sum_bij (fun j _ => X.get j) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro j hj
          exact Finset.mem_filter.mpr ⟨(mem_captured ..).mpr
            ((mem_captured (p ∘ X.get) x j).mp hj),X.get_mem j⟩
        · exact fun _ _ _ _ h => hn.get_inj_iff.mp h
        · intro i hi
          obtain ⟨hc,hX⟩ := Finset.mem_filter.mp hi
          obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hX
          exact ⟨j,(mem_captured ..).mpr ((mem_captured p x (X.get j)).mp hc),rfl⟩
  obtain ⟨he,hmax⟩ := answer_spec d (p ∘ X.get) (fun _ => 1) (fun _ => true)
    (w ∘ X.get) (fun _ => zero_le_one) (fun i => hw (X.get i))
  refine ⟨he.le.trans ?_,fun y hy => le_trans ?_ (hmax y)⟩
  · rw [eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hw i)
  · rw [eq,Finset.filter_true_of_mem hy]

private theorem best_le_at {A : Type} {f : A → ℝ} {a b : A × ℝ}
    (ha : a.2 ≤ f a.1) (hb : b.2 ≤ f b.1) : (best a b).2 ≤ f (best a b).1 := by
  rcases best_cases a b with h|h
  · rw [h]; exact ha
  · rw [h]; exact hb

private theorem sweep_spec (d : ℕ) (p : I → Point (d+2)) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (U : List (List I)) (hn : ∀ X ∈ U, X.Nodup)
    (a : Winner (d+2)) (ha : a.2 ≤ prize (captured p a.1) w) :
    let z := sweep d p w U a
    z.2 ≤ prize (captured p z.1) w ∧ a.2 ≤ z.2 ∧ ∀ X ∈ U, (probe d p w X).2 ≤ z.2 := by
  induction U generalizing a with
  | nil => exact ⟨ha,le_rfl,by simp⟩
  | cons X U ih =>
    rw [List.forall_mem_cons] at hn
    obtain ⟨hu,hl,hr⟩ := ih hn.2 (best a (probe d p w X))
      (best_le_at (f := fun x => prize (captured p x) w) ha (probe_spec d p w hw X hn.1).1)
    refine ⟨hu,(left_le_best _ _).trans hl,?_⟩
    rw [List.forall_mem_cons]
    exact ⟨(right_le_best _ _).trans hl,hr⟩

theorem sweep_covered (d : ℕ) (p : I → Point (d+2)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (U : List (List I)) (hn : ∀ X ∈ U, X.Nodup)
    (hc : ∀ x : Point (d+2), (captured p x).Nonempty →
      ∃ X ∈ U, ∀ i ∈ captured p x, i ∈ X) :
    let z := best (sweep d p w U (0,-1)) (0,0)
    z.2 = prize (captured p z.1) w ∧ ∀ y, prize (captured p y) w ≤ z.2 := by
  intro z
  have h0 : 0 ≤ prize (captured p 0) w := Finset.sum_nonneg fun i _ => hw i
  obtain ⟨hu,_,hl⟩ := sweep_spec d p w hw U hn (0,-1)
    ((neg_nonpos.mpr zero_le_one).trans h0)
  have hmax (y : Point (d+2)) : prize (captured p y) w ≤ z.2 := by
    rcases (captured p y).eq_empty_or_nonempty with h|h
    · rw [h,prize,Finset.sum_empty]
      exact right_le_best _ (0,0)
    · obtain ⟨X,hX,hy⟩ := hc y h
      exact ((probe_spec d p w hw X (hn X hX)).2 y hy).trans
        ((hl X hX).trans (left_le_best _ _))
  have hz : z.2 ≤ prize (captured p z.1) w :=
    best_le_at (f := fun x => prize (captured p x) w) hu h0
  exact ⟨le_antisymm hz (hmax z.1),hmax⟩

theorem result_spec (d : ℕ) (p : I → Point (d+2)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (L : List I) (hn : ∀ X ∈ family p L, X.Nodup)
    (hc : ∀ x : Point (d+2), (captured p x).Nonempty →
      ∃ X ∈ family p L, ∀ i ∈ captured p x, i ∈ X) :
    let z := result d p w L
    z.2 = prize (captured p z.1) w ∧ ∀ y, prize (captured p y) w ≤ z.2 :=
  sweep_covered d p w hw (family p L) hn hc

end Lumii.Localize
