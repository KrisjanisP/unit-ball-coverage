import Lumii.PlaneCut.Visit

/-! An explicit enclosing square and one genuine wall split. This example
discharges the geometry contract, with no bound on its two leaf loads. -/

open Set Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut
noncomputable section

def boxRadius (S : Finset Key) : ℝ :=
  1 + (insert 0 (S.image fun k => ‖k.1‖ + Real.sqrt k.2)).max' (by simp)

theorem boxRadius_pos (S : Finset Key) : 0 < boxRadius S := by
  have h : (0 : ℝ) ≤ (insert 0 (S.image fun k => ‖k.1‖ + Real.sqrt k.2)).max'
      (by simp) := Finset.le_max' _ _ (by simp)
  unfold boxRadius
  linarith

def box (l u r : ℝ) : Set Plane :=
  {x | l < x 0 ∧ x 0 < u ∧ -r < x 1 ∧ x 1 < r}

theorem box_open (l u r : ℝ) : IsOpen (box l u r) := by
  have h0 : Continuous (fun x : Plane => x 0) := by fun_prop
  have h1 : Continuous (fun x : Plane => x 1) := by fun_prop
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter
    ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))

theorem box_convex (l u r : ℝ) : Convex ℝ (box l u r) := by
  intro x hx y hy a b ha hb hab
  simp only [box, mem_ofPred_eq] at hx hy ⊢
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
  have h0 := (convex_Ioo l u) ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ha hb hab
  have h1 := (convex_Ioo (-r) r) ⟨hx3, hx4⟩ ⟨hy3, hy4⟩ ha hb hab
  simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Ioo] using
    And.intro h0.1 (And.intro h0.2 h1)

def boxEdge (r : ℝ) (hr : 0 < r) : Edge :=
  Edge.wall 0 (-r) r (by linarith)

def boxPlan (r : ℝ) (hr : 0 < r) : Plan (Option Bool) where
  cell
    | none => box (-r) r r
    | some true => box (-r) 0 r
    | some false => box 0 r r
  probe
    | none => point 0 0
    | some true => point (-r / 2) 0
    | some false => point (r / 2) 0
  cuts
    | none => [.edge (boxEdge r hr)]
    | some _ => []
  children
    | none => [some true, some false]
    | some _ => []

theorem boxPlan_ready (r : ℝ) (hr : 0 < r) :
    Ready (boxPlan r hr) 1 none := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    simp only [boxPlan, List.mem_cons, List.not_mem_nil, or_false,
      or_and_right, exists_or, exists_eq_left, Feature.region]
    have hedge : x ∈ (boxEdge r hr).region ↔ x 0 = 0 ∧ -r < x 1 ∧ x 1 < r := by
      constructor
      · rintro ⟨t, ht, he⟩
        have h0 := congrArg (fun z : Plane => z 0) he
        have h1 := congrArg (fun z : Plane => z 1) he
        simp only [boxEdge, Edge.wall, point] at h0 h1
        simp only [boxEdge, Edge.wall, mem_Ioo] at ht
        exact ⟨h0.symm, h1 ▸ ht.1, h1 ▸ ht.2⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨x 1, ⟨h1, h2⟩, ?_⟩
        apply (WithLp.ext_iff 2).mpr
        funext i
        fin_cases i <;> simp [boxEdge, Edge.wall, point, h0]
    rw [hedge]
    simp only [box, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_trichotomy (x 0) 0 with h | h | h
      · exact Or.inr (Or.inl ⟨h1, h, h3, h4⟩)
      · exact Or.inl ⟨h, h3, h4⟩
      · exact Or.inr (Or.inr ⟨h, h2, h3, h4⟩)
    · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
      · exact ⟨by linarith, by linarith, h1, h2⟩
      · exact ⟨h0, by linarith, h2, h3⟩
      · exact ⟨by linarith, h1, h2, h3⟩
  · have hedge0 : ∀ x ∈ (boxEdge r hr).region, x 0 = 0 := by
      rintro x ⟨t, _, rfl⟩
      simp [boxEdge, Edge.wall, point]
    have hleft : Disjoint (boxEdge r hr).region (box (-r) 0 r) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      have h := hedge0 x hx
      change -r < x 0 ∧ x 0 < 0 ∧ _ at hy
      linarith [hy.2.1]
    have hright : Disjoint (boxEdge r hr).region (box 0 r r) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      have h := hedge0 x hx
      change 0 < x 0 ∧ _ at hy
      linarith [hy.1]
    have hlr : Disjoint (box (-r) 0 r) (box 0 r r) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      change -r < x 0 ∧ x 0 < 0 ∧ _ at hx
      change 0 < x 0 ∧ _ at hy
      linarith [hx.2.1, hy.1]
    simpa [Plan.parts, boxPlan, Feature.region, List.pairwise_cons] using
      And.intro (And.intro hleft hright) hlr
  · intro c hc
    simp only [boxPlan, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨box_open _ _ _, (box_convex _ _ _).isPreconnected, by
        change -r < -r / 2 ∧ -r / 2 < 0 ∧ -r < 0 ∧ 0 < r
        exact ⟨by linarith, by linarith, by linarith, hr⟩⟩
    · exact ⟨box_open _ _ _, (box_convex _ _ _).isPreconnected, by
        change 0 < r / 2 ∧ r / 2 < r ∧ -r < 0 ∧ 0 < r
        exact ⟨by linarith, by linarith, by linarith, hr⟩⟩
  · simp [boxPlan, Ready]

theorem box_encloses (S : Finset Key) (k : Key) (hk : k ∈ S) (x : Plane)
    (hx : ‖x - k.1‖ ^ 2 ≤ k.2) : x ∈ box (-(boxRadius S)) (boxRadius S) (boxRadius S) := by
  have hs : ‖k.1‖ + Real.sqrt k.2 ≤ boxRadius S - 1 := by
    have h := Finset.le_max' (insert 0 (S.image fun k => ‖k.1‖ + Real.sqrt k.2))
      (‖k.1‖ + Real.sqrt k.2) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, hk, rfl⟩))
    dsimp [boxRadius]
    linarith
  have hkpos : 0 ≤ k.2 := le_trans (sq_nonneg _) hx
  have hsqrt := Real.sq_sqrt hkpos
  have hd : ‖x - k.1‖ ≤ Real.sqrt k.2 := by
    nlinarith [norm_nonneg (x - k.1), Real.sqrt_nonneg k.2]
  have hn : ‖x‖ ≤ ‖x - k.1‖ + ‖k.1‖ := by
    simpa using norm_add_le (x - k.1) k.1
  have hn' : ‖x‖ < boxRadius S := by linarith
  have hsq := norm_sq_plane x
  have h0 := sq_nonneg (x 0)
  have h1 := sq_nonneg (x 1)
  have hnorm := norm_nonneg x
  have hcoord0 : -‖x‖ ≤ x 0 ∧ x 0 ≤ ‖x‖ := by
    constructor <;> nlinarith [sq_nonneg (‖x‖ + x 0), sq_nonneg (‖x‖ - x 0)]
  have hcoord1 : -‖x‖ ≤ x 1 ∧ x 1 ≤ ‖x‖ := by
    constructor <;> nlinarith [sq_nonneg (‖x‖ + x 1), sq_nonneg (‖x‖ - x 1)]
  simp only [box, mem_ofPred_eq]
  exact ⟨by linarith [hcoord0.1], by linarith [hcoord0.2],
    by linarith [hcoord1.1], by linarith [hcoord1.2]⟩

theorem box_planeDepth_spec (S : Finset Key) (inside outside : Weight)
    (hp : ∀ k ∈ S, 0 < k.2) (hn : ∀ k ∈ S, 0 ≤ inside k ∧ 0 ≤ outside k) :
    let r := boxRadius S
    let result := planeDepth (boxPlan r (boxRadius_pos S)) 1 none (point r r) S inside outside
    result.2 = realScore S inside outside result.1 ∧
      ∀ x, realScore S inside outside x ≤ result.2 := by
  apply planeDepth_spec _ _ _ _ S inside outside hp hn (boxPlan_ready _ _)
  · simp [boxPlan, box, point]
  · exact box_encloses S

end
end Lumii.PlaneCut
