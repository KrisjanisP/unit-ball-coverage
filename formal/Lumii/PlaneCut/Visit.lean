import Lumii.PlaneCut.Order

/-!
Algorithm 2 on a supplied cutting. The plan describes geometry, not scores,
lists, offsets, or winners. A carry is a node with no features and a single
child with the same region. Neither a split nor a leaf needs a local optimum
in its open interior. A leaf may make no change to the incumbent.
-/

open Set Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut
noncomputable section

inductive Feature
  | vertex (x : Plane)
  | edge (e : Edge)

def Feature.region : Feature → Set Plane
  | .vertex x => {x}
  | .edge e => e.region

def Feature.search (F : Finset Key) (inside outside : Weight) (b : ℝ) : Feature → Answer
  | .vertex x => (x, b + realScore F inside outside x)
  | .edge e => e.search F inside outside b

theorem Feature.search_spec (a : Feature) (F : Finset Key) (inside outside : Weight) (b : ℝ) :
    Maximizes a.region (fun x => b + realScore F inside outside x)
      (a.search F inside outside b) := by
  cases a with
  | vertex x => exact ⟨rfl, rfl, fun y hy => by rw [show y = x from hy]; exact le_rfl⟩
  | edge e => exact e.search_spec F inside outside b

structure Plan (ι : Type*) where
  cell : ι → Set Plane
  probe : ι → Plane
  cuts : ι → List Feature
  children : ι → List ι

variable {ι : Type*}

def Plan.parts (P : Plan ι) (i : ι) : List (Set Plane) :=
  (P.cuts i).map Feature.region ++ (P.children i).map P.cell

/-- Local obligations on the geometry produced by a split. -/
structure Split (P : Plan ι) (i : ι) : Prop where
  cover : ∀ x, x ∈ P.cell i ↔
    (∃ a ∈ P.cuts i, x ∈ a.region) ∨ (∃ c ∈ P.children i, x ∈ P.cell c)
  separate : (P.parts i).Pairwise Disjoint
  child : ∀ c ∈ P.children i,
    IsOpen (P.cell c) ∧ IsPreconnected (P.cell c) ∧ P.probe c ∈ P.cell c

/-- Only require contracts on nodes actually reached before the stop level. -/
def Ready (P : Plan ι) : ℕ → ι → Prop
  | 0, _ => True
  | n+1, i => Split P i ∧ ∀ c ∈ P.children i, Ready P n c

def leafPoints (F : Finset Key) (T : Set Plane) : Finset Plane := by
  classical
  exact (witnesses F).filter (· ∈ T)

def visit (P : Plan ι) (inside outside : Weight) :
    ℕ → ι → Finset Key → ℝ → Answer → Answer
  | 0, i, F, b, acc =>
    (Listing.enumerate (leafPoints F (P.cell i))).foldl
      (fun r x => best r (x, b + realScore F inside outside x)) acc
  | n+1, i, F, b, acc =>
    let afterCuts := (P.cuts i).foldl
      (fun r a => best r (a.search F inside outside b)) acc
    (P.children i).foldl (fun r c =>
      let G := conflicts F (P.cell c)
      let d := b + realScore (F \ G) inside outside (P.probe c)
      visit P inside outside n c G d r) afterCuts

/-- An accumulator's score is exact, never decreases and covers the
requested candidates. `D` denotes the global score, even outside the cell. -/
structure Improves (D : Plane → ℝ) (before : Answer) (target : Plane → Prop)
    (result : Answer) : Prop where
  exactScore : result.2 = D result.1
  keeps : before.2 ≤ result.2
  covers : ∀ x, target x → D x ≤ result.2

private theorem compare_spec {D : Plane → ℝ} {a r : Answer} {target : Plane → Prop}
    (hr : r.2 = D r.1) (ha : a.2 = D a.1) (hs : ∀ x, target x → D x ≤ a.2) :
    Improves D r target (best r a) := by
  refine ⟨?_, left_le_best _ _, fun x hx => (hs x hx).trans (right_le_best _ _)⟩
  rcases best_cases r a with h | h
  · rw [h]; exact hr
  · rw [h]; exact ha

private theorem fold_spec {α : Type*} (D : Plane → ℝ) (L : List α)
    (step : Answer → α → Answer) (target : α → Plane → Prop)
    (h : ∀ a ∈ L, ∀ r : Answer, r.2 = D r.1 → Improves D r (target a) (step r a))
    (r : Answer) (hr : r.2 = D r.1) :
    Improves D r (fun x => ∃ a ∈ L, target a x) (L.foldl step r) := by
  induction L generalizing r with
  | nil => exact ⟨hr, le_rfl, by simp⟩
  | cons a L ih =>
    have hs := h a (by simp) r hr
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (step r a) hs.exactScore
    refine ⟨ht.exactScore, hs.keeps.trans ht.keeps, ?_⟩
    rintro x ⟨b, hb, hx⟩
    rcases List.mem_cons.mp hb with rfl | hm
    · exact (hs.covers _ hx).trans ht.keeps
    · exact ht.covers _ ⟨_, hm, hx⟩

theorem visit_spec (P : Plan ι) (inside outside : Weight) (D : Plane → ℝ)
    {n : ℕ} {i : ι} {F : Finset Key} {b : ℝ} {r : Answer}
    (h : Ready P n i) (hp : ∀ k ∈ F, 0 < k.2)
    (hs : ∀ x ∈ P.cell i, D x = b + realScore F inside outside x)
    (hr : r.2 = D r.1) :
    Improves D r (fun x => x ∈ P.cell i ∧ x ∈ witnesses F)
      (visit P inside outside n i F b r) := by
  classical
  induction n generalizing i F b r with
  | zero =>
    have hL := fold_spec D (Listing.enumerate (leafPoints F (P.cell i)))
      (fun a x => best a (x, b + realScore F inside outside x)) (fun x y => y = x)
      (by
        intro x hx a ha
        have hi := (Finset.mem_filter.mp (Listing.mem.mp hx)).2
        apply compare_spec ha (hs x hi).symm
        intro y hxy
        rw [hxy]
        exact (hs x hi).le) r hr
    refine ⟨hL.exactScore, hL.keeps, ?_⟩
    rintro x ⟨hx, hm⟩
    exact hL.covers _ ⟨x, Listing.mem.mpr (Finset.mem_filter.mpr ⟨hm, hx⟩), rfl⟩
  | succ n ih =>
    obtain ⟨split, ready⟩ := h
    have hB := fold_spec D (P.cuts i) (fun a c => best a (c.search F inside outside b))
      (fun c x => x ∈ c.region) (by
        intro c hc a ha
        have hin : c.region ⊆ P.cell i :=
          fun _ hx => (split.cover _).mpr (Or.inl ⟨c, hc, hx⟩)
        obtain ⟨hm, he, hb⟩ := c.search_spec F inside outside b
        apply compare_spec ha (he.trans (hs _ (hin hm)).symm)
        exact fun x hx => (hs x (hin hx)).le.trans (hb x hx)) r hr
    have hC := fold_spec D (P.children i)
      (fun a c => visit P inside outside n c (conflicts F (P.cell c))
        (b + realScore (F \ conflicts F (P.cell c)) inside outside (P.probe c)) a)
      (fun c x => x ∈ P.cell c ∧ x ∈ witnesses F) (by
        intro c hc a ha
        obtain ⟨_, connected, hz⟩ := split.child c hc
        have sub : P.cell c ⊆ P.cell i :=
          fun _ hx => (split.cover _).mpr (Or.inr ⟨c, hc, hx⟩)
        have hoff : ∀ x ∈ P.cell c, D x =
            b + realScore (F \ conflicts F (P.cell c)) inside outside (P.probe c) +
              realScore (conflicts F (P.cell c)) inside outside x := by
          intro x hx
          rw [hs x (sub hx), child_score inside outside connected hz hx, add_assoc]
        have step := ih (ready c hc) (fun k hk => hp k (conflicts_subset hk)) hoff ha
        refine ⟨step.exactScore, step.keeps, ?_⟩
        rintro x ⟨hx, hm⟩
        exact step.covers x ⟨hx, (leaf_witness_iff hp hx).mpr hm⟩) _ hB.exactScore
    refine ⟨hC.exactScore, hB.keeps.trans hC.keeps, ?_⟩
    rintro x ⟨hx, hm⟩
    rcases (split.cover x).mp hx with hb | ⟨c, hc, hx⟩
    · exact (hB.covers _ hb).trans hC.keeps
    · exact hC.covers _ ⟨c, hc, hx, hm⟩

/-- Start at a point outside the enclosing open rectangle. -/
def planeDepth (P : Plan ι) (n : ℕ) (root : ι) (corner : Plane)
    (S : Finset Key) (inside outside : Weight) : Answer :=
  visit P inside outside n root S 0 (corner, ∑ k ∈ S, outside k)

/-- The finite global optimizer is used only in the proof. The search
forms witnesses from local lists at leaves and nowhere else. -/
theorem planeDepth_spec (P : Plan ι) (n : ℕ) (root : ι) (corner : Plane)
    (S : Finset Key) (inside outside : Weight)
    (hp : ∀ k ∈ S, 0 < k.2) (hn : ∀ k ∈ S, 0 ≤ inside k ∧ 0 ≤ outside k)
    (h : Ready P n root) (hc : corner ∉ P.cell root)
    (hencl : ∀ k ∈ S, ∀ x : Plane, ‖x - k.1‖ ^ 2 ≤ k.2 → x ∈ P.cell root) :
    let r := planeDepth P n root corner S inside outside
    r.2 = realScore S inside outside r.1 ∧ ∀ x, realScore S inside outside x ≤ r.2 := by
  have ho : ∀ x ∉ P.cell root, realScore S inside outside x = ∑ k ∈ S, outside k :=
    fun x hx => score_off inside outside fun k hk =>
      lt_of_not_ge (fun he => hx (hencl k hk x he))
  have done := visit_spec P inside outside (realScore S inside outside)
    (r := (corner, ∑ k ∈ S, outside k)) (b := 0) h hp
    (fun x _ => (zero_add _).symm) (ho _ hc).symm
  obtain ⟨hw, hmax⟩ := real_solver_spec S hp inside outside hn
  refine ⟨done.exactScore, fun x => (hmax x).trans ?_⟩
  by_cases hm : bestOn S (realScore S inside outside) ∈ P.cell root
  · exact done.covers _ ⟨hm, hw⟩
  · exact (ho _ hm).le.trans done.keeps

end
end Lumii.PlaneCut
