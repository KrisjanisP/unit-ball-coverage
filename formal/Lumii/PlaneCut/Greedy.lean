import Lumii.PlaneCut.Order

/-! Conditional minimization over a finite pool and removal of repeated draws. -/

namespace Lumii.PlaneCut.Sample

open scoped BigOperators

/-- Scan the pool for a minimum. Its enumeration order resolves ties. -/
noncomputable def pick {K : Type*} [Listing K] (pool : Finset K) (hp : pool.Nonempty)
    (f : K → ℝ) : K := by
  classical
  let L := Listing.enumerate pool
  exact L.foldl (fun a b => if f b < f a then b else a) (L.head (Listing.ne_nil hp))

private theorem fold_spec {K : Type*} (f : K → ℝ) (xs : List K) (a : K) :
    (xs.foldl (fun a b => if f b < f a then b else a) a = a ∨
      xs.foldl (fun a b => if f b < f a then b else a) a ∈ xs) ∧
    f (xs.foldl (fun a b => if f b < f a then b else a) a) ≤ f a ∧
    ∀ b ∈ xs, f (xs.foldl (fun a b => if f b < f a then b else a) a) ≤ f b := by
  classical
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    let c := if f x < f a then x else a
    change (xs.foldl (fun a b => if f b < f a then b else a) c = a ∨
      xs.foldl (fun a b => if f b < f a then b else a) c ∈ x :: xs) ∧
      f (xs.foldl (fun a b => if f b < f a then b else a) c) ≤ f a ∧
      ∀ b ∈ x :: xs, f (xs.foldl (fun a b => if f b < f a then b else a) c) ≤ f b
    have hc : c = x ∨ c = a := by dsimp [c]; split <;> simp
    have hca : f c ≤ f a := by dsimp [c]; split <;> linarith
    have hcx : f c ≤ f x := by dsimp [c]; split <;> linarith
    obtain ⟨hm, ha, hx⟩ := ih c
    refine ⟨?_, le_trans ha hca, ?_⟩
    · rcases hm with hm | hm
      · rcases hc with hc | hc
        · exact Or.inr (List.mem_cons.mpr (Or.inl (hm.trans hc)))
        · exact Or.inl (hm.trans hc)
      · exact Or.inr (List.mem_cons_of_mem _ hm)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact le_trans ha hcx
      · exact hx b hb

theorem pick_mem {K : Type*} [Listing K] (pool : Finset K) (hp : pool.Nonempty) (f : K → ℝ) :
    pick pool hp f ∈ pool := by
  classical
  let L := Listing.enumerate pool
  obtain ⟨h, _, _⟩ := fold_spec f L (L.head (Listing.ne_nil hp))
  rcases h with h | h
  · have eq : pick pool hp f = L.head (Listing.ne_nil hp) := h
    rw [eq]
    exact Listing.mem.mp (List.head_mem (Listing.ne_nil hp))
  · exact Listing.mem.mp h

theorem pick_le {K : Type*} [Listing K] (pool : Finset K) (hp : pool.Nonempty) (f : K → ℝ)
    {k : K} (hk : k ∈ pool) : f (pick pool hp f) ≤ f k := by
  classical
  exact (fold_spec f (Listing.enumerate pool)
    ((Listing.enumerate pool).head (Listing.ne_nil hp))).2.2 k (Listing.mem.mpr hk)

noncomputable def greedy {K : Type*} [Listing K] (pool : Finset K) (hp : pool.Nonempty)
    (V : ℕ → List K → ℝ) : ℕ → List K → List K
  | 0, L => L
  | n+1, L => greedy pool hp V n (pick pool hp (fun k => V n (k::L)) :: L)

theorem greedy_spec {K : Type*} [Listing K] (pool : Finset K) (hp : pool.Nonempty)
    (w : K → ℝ) (hw : ∀ k ∈ pool, 0 ≤ w k) (hs : ∑ k ∈ pool, w k = 1)
    (V : ℕ → List K → ℝ) (t : ℕ)
    (hV : ∀ n < t, ∀ L : List K, (∀ k ∈ L, k ∈ pool) →
      n+1+L.length=t → ∑ k ∈ pool, w k * V n (k::L) ≤ V (n+1) L) :
    let L := greedy pool hp V t []
    L.length = t ∧ (∀ k ∈ L, k ∈ pool) ∧ V 0 L ≤ V t [] := by
  have aux : ∀ n L, n + L.length = t → (∀ k ∈ L, k ∈ pool) →
      (greedy pool hp V n L).length = t ∧
      (∀ k ∈ greedy pool hp V n L, k ∈ pool) ∧
      V 0 (greedy pool hp V n L) ≤ V n L := by
    intro n
    induction n with
    | zero =>
      intro L hl hm
      simpa [greedy] using And.intro hl (And.intro hm (le_refl (V 0 L)))
    | succ n ih =>
      intro L hl hm
      let a := pick pool hp (fun k => V n (k :: L))
      have ha : a ∈ pool := pick_mem pool hp _
      have hm' : ∀ k ∈ a :: L, k ∈ pool := by
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ha
        · exact hm k hk
      have hl' : n + (a :: L).length = t := by simp; omega
      obtain ⟨hlength, hmem, hbound⟩ := ih (a :: L) hl' hm'
      have havg : V n (a :: L) ≤ (∑ k ∈ pool, w k * V n (k :: L)) := by
        calc
          V n (a :: L) = (∑ k ∈ pool, w k * V n (a :: L)) := by
            simp only [← Finset.sum_mul, hs, one_mul]
          _ ≤ (∑ k ∈ pool, w k * V n (k :: L)) := Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left
              (pick_le pool hp (fun k => V n (k :: L)) hk) (hw k hk)
      have hn : n < t := by omega
      have hv := hV n hn L hm (by omega)
      exact ⟨hlength, hmem, le_trans hbound (le_trans havg hv)⟩
  exact aux t [] (by simp) (by simp)

open scoped Classical

noncomputable def pairsIn {K : Type*} (r : K → K → Prop) : List K → ℕ
  | [] => 0
  | k :: L => (L.filter (fun y => decide (r k y))).length + pairsIn r L

theorem ordered_pairs_le {K : Type*} [DecidableEq K] (r : K → K → Prop)
    (hsym : ∀ ⦃x y⦄, r x y → r y x) (hirr : ∀ x, ¬ r x x) (L : List K) :
    (((L.toFinset ×ˢ L.toFinset).filter (fun p => r p.1 p.2)).card) ≤
      2 * pairsIn r L := by
  classical
  induction L with
  | nil => simp [pairsIn]
  | cons k L ih =>
    let s := L.toFinset
    let N := (L.filter (fun y => decide (r k y))).toFinset
    let A := (s ×ˢ s).filter (fun p => r p.1 p.2)
    let B := {k} ×ˢ N
    let C := N ×ˢ {k}
    have hsub :
        (((k :: L).toFinset ×ˢ (k :: L).toFinset).filter (fun p => r p.1 p.2))
          ⊆ A ∪ B ∪ C := by
      intro p hp
      obtain ⟨hp, hr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      simp only [List.toFinset_cons, Finset.mem_insert] at hp1 hp2
      have hn : ∀ y, y ∈ N ↔ y ∈ s ∧ r k y := by
        intro y
        simp [N, s]
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · exact False.elim (hirr k (by simpa [h1, h2] using hr))
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_product.mpr ⟨by simpa using h1, (hn _).2 ⟨h2, by simpa [h1] using hr⟩⟩
      · apply Finset.mem_union_right
        exact Finset.mem_product.mpr ⟨(hn _).2 ⟨h1, by simpa [h2] using hsym hr⟩, by simpa using h2⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hr⟩
    have hN : N.card ≤ (L.filter (fun y => decide (r k y))).length :=
      List.toFinset_card_le _
    have hcount := Finset.card_le_card hsub
    have hu := Finset.card_union_le (A ∪ B) C
    have huv := Finset.card_union_le A B
    have hb : B.card = N.card := by simp [B]
    have hc : C.card = N.card := by simp [C]
    change A.card ≤ 2 * pairsIn r L at ih
    simp only [pairsIn]
    omega

end Lumii.PlaneCut.Sample
