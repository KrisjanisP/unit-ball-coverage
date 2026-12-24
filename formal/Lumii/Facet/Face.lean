import Lumii.StereographicCaps

/-! The face containing the origin inside one unit circle and outside a finite family
of others. Strict radial contraction gives a unique frontier point in every direction. -/

namespace Lumii.Facet

open Lumii.SphereChart

noncomputable section

variable {ι : Type}

def region (c : ι → Plane) : Set Plane :=
  {x | ‖x‖ < 1 ∧ ∀ i, 1 < dist x (c i)}

def closedRegion (c : ι → Plane) : Set Plane :=
  {x | ‖x‖ ≤ 1 ∧ ∀ i, 1 ≤ dist x (c i)}

def complement (c : ι → Plane) : Set Plane :=
  {x | ‖x‖ ≠ 1 ∧ ∀ i, dist x (c i) ≠ 1}

def radial (x : Plane) := ‖x‖⁻¹ • x

variable {c : ι → Plane} {x y : Plane}

theorem region_subset_closedRegion (c : ι → Plane) : region c ⊆ closedRegion c :=
  fun _ hx => ⟨hx.1.le, fun i => (hx.2 i).le⟩

theorem region_subset_complement (c : ι → Plane) : region c ⊆ complement c :=
  fun _ hx => ⟨hx.1.ne, fun i => (hx.2 i).ne'⟩

theorem zero_mem_region (hc : ∀ i, 2 < ‖c i‖ ^ 2) : 0 ∈ region c := by
  refine ⟨by simp, fun i => ?_⟩
  rw [dist_zero_left, ← sq_lt_sq₀ zero_le_one (norm_nonneg _)]
  linarith [hc i]

/-- Even a point tight on several circles moves strictly inside the face. -/
theorem smul_mem_region (hc : ∀ i, 2 < ‖c i‖ ^ 2) (hx : x ∈ closedRegion c)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : t • x ∈ region c := by
  constructor
  · rw [norm_smul_of_nonneg ht]
    exact (mul_le_of_le_one_right ht hx.1).trans_lt ht'
  intro i
  have hdist : 0 ≤ dist x (c i) ^ 2 - 1 := by
    have h := (sq_le_sq₀ zero_le_one dist_nonneg).mpr (hx.2 i)
    simpa using sub_nonneg.mpr h
  have hnorm : t * ‖x‖ ^ 2 ≤ 1 := by
    refine (mul_le_of_le_one_left (sq_nonneg _) ht'.le).trans ?_
    simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hx.1
  have hpos : 0 < ‖c i‖ ^ 2 - 1 - t * ‖x‖ ^ 2 := by linarith [hc i]
  have he : dist (t • x) (c i) ^ 2 - 1 =
      t * (dist x (c i) ^ 2 - 1) + (1 - t) * (‖c i‖ ^ 2 - 1 - t * ‖x‖ ^ 2) := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real,
      real_inner_smul_left, norm_smul_of_nonneg ht]
    ring
  rw [← sq_lt_sq₀ zero_le_one dist_nonneg, one_pow, ← sub_pos, he]
  exact add_pos_of_nonneg_of_pos (mul_nonneg ht hdist) (mul_pos (sub_pos.mpr ht') hpos)

theorem starConvex_region (hc : ∀ i, 2 < ‖c i‖ ^ 2) : StarConvex ℝ 0 (region c) := by
  apply starConvex_zero_iff.mpr
  intro x hx t ht ht'
  rcases ht'.eq_or_lt with rfl | h
  · simpa using hx
  exact smul_mem_region hc (region_subset_closedRegion c hx) ht h

/-- On the component of zero, no circle test can change sign. -/
theorem region_eq_connectedComponentIn (hc : ∀ i, 2 < ‖c i‖ ^ 2) :
    region c = connectedComponentIn (complement c) 0 := by
  have h0 := zero_mem_region hc
  have hconn := ((starConvex_region hc).isPathConnected h0).isConnected.isPreconnected
  refine Set.Subset.antisymm
    (hconn.subset_connectedComponentIn h0 (region_subset_complement c)) ?_
  intro x hx
  have hz := mem_connectedComponentIn (region_subset_complement c h0)
  have hs : IsPreconnected (connectedComponentIn (complement c) 0) :=
    isPreconnected_connectedComponentIn
  constructor
  · by_contra! h
    obtain ⟨y, hy, he⟩ := hs.intermediate_value₂ hz hx continuous_norm.continuousOn
      continuousOn_const h0.1.le h
    exact (connectedComponentIn_subset _ _ hy).1 he
  intro i
  by_contra! h
  have hd : Continuous (fun z : Plane => dist z (c i)) := continuous_id.dist continuous_const
  obtain ⟨y, hy, he⟩ := hs.intermediate_value₂ hx hz hd.continuousOn
    continuousOn_const h (h0.2 i).le
  exact (connectedComponentIn_subset _ _ hy).2 i he

theorem isClosed_closedRegion (c : ι → Plane) : IsClosed (closedRegion c) := by
  rw [closedRegion, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.dist continuous_const))

theorem closedRegion_eq_closure (hc : ∀ i, 2 < ‖c i‖ ^ 2) :
    closedRegion c = closure (region c) := by
  refine Set.Subset.antisymm ?_
    (closure_minimal (region_subset_closedRegion c) (isClosed_closedRegion c))
  intro x hx
  have hseg : openSegment ℝ 0 x ⊆ region c := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    rw [smul_zero, zero_add]
    exact smul_mem_region hc hx hb.le (by linarith)
  exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ℝ 0 x))

variable [Fintype ι]

theorem isOpen_region (c : ι → Plane) : IsOpen (region c) := by
  rw [region, Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_id.dist continuous_const))

theorem frontier_region (hc : ∀ i, 2 < ‖c i‖ ^ 2) :
    frontier (region c) = closedRegion c \ region c := by
  rw [(isOpen_region c).frontier_eq, closedRegion_eq_closure hc]

theorem mem_frontier_iff (hc : ∀ i, 2 < ‖c i‖ ^ 2) :
    x ∈ frontier (region c) ↔ x ∈ closedRegion c ∧ x ∉ region c := by
  rw [frontier_region hc, Set.mem_sdiff]

theorem frontier_ne_zero (hc : ∀ i, 2 < ‖c i‖ ^ 2) (hx : x ∈ frontier (region c)) :
    x ≠ 0 := by
  rintro rfl
  exact ((mem_frontier_iff hc).mp hx).2 (zero_mem_region hc)

theorem continuousOn_radial (hc : ∀ i, 2 < ‖c i‖ ^ 2) :
    ContinuousOn radial (frontier (region c)) := by
  exact (continuous_norm.continuousOn.inv₀ fun _ hx =>
    norm_ne_zero_iff.mpr (frontier_ne_zero hc hx)).smul continuousOn_id

private theorem norm_le_of_radial_eq (hc : ∀ i, 2 < ‖c i‖ ^ 2)
    (hx : x ∈ frontier (region c)) (hy : y ∈ frontier (region c))
    (h : radial x = radial y) : ‖x‖ ≤ ‖y‖ := by
  by_contra! hlt
  have hxy : (‖y‖ / ‖x‖) • x = y := by
    rw [div_eq_mul_inv, mul_smul]
    change ‖y‖ • radial x = y
    rw [h, radial, smul_inv_smul₀ (norm_ne_zero_iff.mpr (frontier_ne_zero hc hy))]
  have ht := (div_lt_one (norm_pos_iff.mpr (frontier_ne_zero hc hx))).mpr hlt
  have hin := smul_mem_region hc ((mem_frontier_iff hc).mp hx).1
    (div_nonneg (norm_nonneg _) (norm_nonneg _)) ht
  exact ((mem_frontier_iff hc).mp hy).2 (hxy ▸ hin)

/-- Each segment from the origin to the unit circle meets the frontier. -/
private theorem segment_meets_frontier (hc : ∀ i, 2 < ‖c i‖ ^ 2) {u : Plane} (hu : ‖u‖ = 1) :
    (segment ℝ 0 u ∩ frontier (region c)).Nonempty := by
  rw [frontier_region hc]
  apply isPreconnected_closed_iff.mp (convex_segment (𝕜 := ℝ) 0 u).isPreconnected
    (closedRegion c) (region c)ᶜ (isClosed_closedRegion c) (isOpen_region c).isClosed_compl
  · intro x _
    by_cases h : x ∈ region c
    · exact Or.inl (region_subset_closedRegion c h)
    exact Or.inr h
  · exact ⟨0, left_mem_segment ℝ 0 u, region_subset_closedRegion c (zero_mem_region hc)⟩
  exact ⟨u, right_mem_segment ℝ 0 u, fun h => h.1.ne hu⟩

theorem radial_bijOn (hc : ∀ i, 2 < ‖c i‖ ^ 2) :
    Set.BijOn radial (frontier (region c)) {u : Plane | ‖u‖ = 1} := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change ‖‖x‖⁻¹ • x‖ = 1
    rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀
      (norm_ne_zero_iff.mpr (frontier_ne_zero hc hx))]
  · intro x hx y hy h
    have hn := le_antisymm (norm_le_of_radial_eq hc hx hy h) (norm_le_of_radial_eq hc hy hx h.symm)
    calc
      x = ‖x‖ • radial x := (smul_inv_smul₀ (norm_ne_zero_iff.mpr (frontier_ne_zero hc hx)) x).symm
      _ = ‖y‖ • radial y := by rw [hn, h]
      _ = y := smul_inv_smul₀ (norm_ne_zero_iff.mpr (frontier_ne_zero hc hy)) y
  intro u hu
  obtain ⟨x, ⟨a, t, _, ht, _, rfl⟩, hx⟩ := segment_meets_frontier hc hu
  rw [smul_zero, zero_add] at hx
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact frontier_ne_zero hc hx (zero_smul ℝ u)
  refine ⟨t • u, hx, ?_⟩
  change ‖u‖ = 1 at hu
  rw [radial, norm_smul_of_nonneg ht, hu, mul_one, inv_smul_smul₀ ht0]

end

end Lumii.Facet
