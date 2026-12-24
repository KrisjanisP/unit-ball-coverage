import Lumii.AnchorCoverage
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
Sufficient sections for the
deepest point among weighted closed balls with individual radii.

`ballWeight p r w y` is the total weight of the closed balls `B(p i, r i)`
that contain `y`. `ballSection p r I` is the set of centres at distance
exactly `r i` from `p i` for every `i ∈ I`.

Proof text for T1, T2a, T2b, T2c, T3 drafted by Gemini 4 Carbon (18 December 2026),
compiled and reviewed by the primary agent.
-/

open Set
open scoped InnerProductSpace

namespace Lumii.BallSections

set_option linter.unusedSectionVars false

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]

/-- Total weight of the closed balls containing `y`. -/
noncomputable def ballWeight (p : ι → E) (r w : ι → ℝ) (y : E) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => dist y (p i) ≤ r i), w i

/-- Centres at the prescribed distance from every site indexed by `I`. -/
def ballSection (p : ι → E) (r : ι → ℝ) (I : Finset ι) : Set E :=
  {c | ∀ i ∈ I, dist c (p i) = r i}

private theorem ballWeight_nonneg (p : ι → E) (r w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (y : E) :
    0 ≤ ballWeight p r w y := by
  classical
  unfold ballWeight
  exact Finset.sum_nonneg (fun i _ => hw i)

private theorem ballWeight_mono_of_le (p : ι → E) (r w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {x y : E}
    (h : ∀ i, dist x (p i) ≤ r i → dist y (p i) ≤ r i) :
    ballWeight p r w x ≤ ballWeight p r w y := by
  classical
  unfold ballWeight
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => hw i)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h i (Finset.mem_filter.mp hi).2⟩

/-- T1. Some maximum-weight point lies on the boundary sphere of some ball. -/
theorem exists_tight_ballWeight_max [Nontrivial E] [Nonempty ι]
    (p : ι → E) (r w : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i) :
    ∃ (c : E) (i : ι), dist c (p i) = r i ∧
      ∀ y, ballWeight p r w y ≤ ballWeight p r w c := by
  classical
  let covered (y : E) : Finset ι := Finset.univ.filter (fun i => dist y (p i) ≤ r i)
  have hweight (y : E) : ballWeight p r w y = ∑ i ∈ covered y, w i := by
    unfold ballWeight
    refine congrArg (fun s => ∑ i ∈ s, w i) ?_
    ext i
    simp only [covered, Finset.mem_filter]
  let V : Finset ℝ := Finset.univ.powerset.image (fun s : Finset ι => ∑ i ∈ s, w i)
  have hR_sub : Set.range (ballWeight p r w) ⊆ (V : Set ℝ) := by
    rintro _ ⟨y, rfl⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨covered y, Finset.mem_powerset.mpr (Finset.subset_univ _),
        (hweight y).symm⟩)
  have hR_fin : (Set.range (ballWeight p r w)).Finite := V.finite_toSet.subset hR_sub
  let Rf : Finset ℝ := hR_fin.toFinset
  have hRf_ne : Rf.Nonempty := ⟨ballWeight p r w 0, hR_fin.mem_toFinset.mpr ⟨0, rfl⟩⟩
  obtain ⟨x, hx⟩ : Rf.max' hRf_ne ∈ Set.range (ballWeight p r w) :=
    hR_fin.mem_toFinset.mp (Finset.max'_mem Rf hRf_ne)
  have hmax (y : E) : ballWeight p r w y ≤ ballWeight p r w x := by
    rw [hx]
    exact Finset.le_max' Rf _ (hR_fin.mem_toFinset.mpr ⟨y, rfl⟩)
  rcases (covered x).eq_empty_or_nonempty with hempty | hs
  · have hx0 : ballWeight p r w x = 0 := by
      rw [hweight, hempty, Finset.sum_empty]
    obtain ⟨j⟩ := ‹Nonempty ι›
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    let v : E := (r j / ‖u‖) • u
    have hv : ‖v‖ = r j := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hr j) (norm_nonneg u)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
    have hdist : dist (p j + v) (p j) = r j := by
      rw [dist_eq_norm, show p j + v - p j = v by abel, hv]
    refine ⟨p j + v, j, hdist, fun y => ?_⟩
    exact (hmax y).trans (hx0.trans_le (ballWeight_nonneg p r w hw (p j + v)))
  · let A : ι → Set E := fun i => Metric.closedBall (p i) (r i)
    let K : Set E := ⋂ i ∈ covered x, A i
    have hxK : x ∈ K := Set.mem_iInter₂.mpr fun _ hi =>
      Metric.mem_closedBall.mpr (Finset.mem_filter.mp hi).2
    have hproper : K ≠ Set.univ := by
      obtain ⟨i, hi⟩ := hs
      have hsub : K ⊆ A i := fun _ hy => Set.mem_iInter₂.mp hy i hi
      have hbounded : Bornology.IsBounded K := Metric.isBounded_closedBall.subset hsub
      intro heq
      exact NormedSpace.unbounded_univ ℝ E (heq ▸ hbounded)
    obtain ⟨c, hc, i, _, hci⟩ := exists_frontier_member_of_closed_inter (covered x) A
      (fun _ _ => Metric.isClosed_closedBall) ⟨x, hxK⟩ hproper
    have hle : ballWeight p r w x ≤ ballWeight p r w c :=
      ballWeight_mono_of_le p r w hw fun k hk =>
        Metric.mem_closedBall.mp
          (Set.mem_iInter₂.mp hc k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
    refine ⟨c, i, Metric.mem_sphere.mp (Metric.frontier_closedBall_subset_sphere hci), ?_⟩
    intro y
    exact (hmax y).trans hle

/-- T2a. Two points with the same distances to the sites in `I` have the
same distance to every point of their affine span. -/
theorem dist_eq_of_mem_affineSpan (p : ι → E) (I : Finset ι) {c c' q : E}
    (h : ∀ i ∈ I, dist c (p i) = dist c' (p i))
    (hq : q ∈ affineSpan ℝ (p '' (I : Set ι))) : dist c q = dist c' q := by
  have hdiff (x : E) :
      dist c x ^ 2 - dist c' x ^ 2 = ‖c‖ ^ 2 - ‖c'‖ ^ 2 - 2 * ⟪c - c', x⟫_ℝ := by
    simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_left]
    ring
  let Q : AffineSubspace ℝ E :=
    { carrier := {x : E | dist c x ^ 2 - dist c' x ^ 2 = 0}
      smul_vsub_vadd_mem' := fun t p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
        have hp₁' : dist c p₁ ^ 2 - dist c' p₁ ^ 2 = 0 := hp₁
        have hp₂' : dist c p₂ ^ 2 - dist c' p₂ ^ 2 = 0 := hp₂
        have hp₃' : dist c p₃ ^ 2 - dist c' p₃ ^ 2 = 0 := hp₃
        show dist c (t • (p₁ -ᵥ p₂) +ᵥ p₃) ^ 2 - dist c' (t • (p₁ -ᵥ p₂) +ᵥ p₃) ^ 2 = 0
        rw [vsub_eq_sub, vadd_eq_add]
        rw [hdiff] at hp₁' hp₂' hp₃' ⊢
        rw [inner_add_right, real_inner_smul_right, inner_sub_right]
        have h12 : ⟪c - c', p₁⟫_ℝ - ⟪c - c', p₂⟫_ℝ = 0 := by linarith
        rw [h12, mul_zero, zero_add]
        exact hp₃' }
  have hsub : p '' (I : Set ι) ⊆ (Q : Set E) := by
    rintro _ ⟨i, hi, rfl⟩
    show dist c (p i) ^ 2 - dist c' (p i) ^ 2 = 0
    rw [h i (Finset.mem_coe.mp hi), sub_self]
  have hqQ : q ∈ Q := (AffineSubspace.le_def' _ Q).mp (affineSpan_le.mpr hsub) q hq
  have hq_sq : dist c q ^ 2 = dist c' q ^ 2 := sub_eq_zero.mp hqQ
  exact le_antisymm
    ((sq_le_sq₀ dist_nonneg dist_nonneg).mp hq_sq.le)
    ((sq_le_sq₀ dist_nonneg dist_nonneg).mp hq_sq.ge)

/-- T2b. If a preconnected section contains a global optimum but also a
non-optimal point, some site outside the affine span of the sites in `I`
can be added while keeping a global optimum in the smaller section. -/
theorem exists_new_tight_site (p : ι → E) (r w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (I : Finset ι) (hS : IsPreconnected (ballSection p r I))
    {cstar z : E} (hc : cstar ∈ ballSection p r I) (hz : z ∈ ballSection p r I)
    (hopt : ∀ y, ballWeight p r w y ≤ ballWeight p r w cstar)
    (hzlt : ballWeight p r w z < ballWeight p r w cstar) :
    ∃ j, p j ∉ affineSpan ℝ (p '' (I : Set ι)) ∧
      ∃ x ∈ ballSection p r (insert j I), ∀ y, ballWeight p r w y ≤ ballWeight p r w x := by
  classical
  let S : Set E := ballSection p r I
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let s : Finset ι := Finset.univ.filter (fun i => dist cstar (p i) ≤ r i)
  let A : ι → Set S := fun k => ((↑) : S → E) ⁻¹' Metric.closedBall (p k) (r k)
  have hclosed : ∀ k ∈ s, IsClosed (A k) := fun _ _ =>
    Metric.isClosed_closedBall.preimage continuous_subtype_val
  have hcA : (⟨cstar, hc⟩ : S) ∈ ⋂ k ∈ s, A k :=
    Set.mem_iInter₂.mpr fun _ hk => Metric.mem_closedBall.mpr (Finset.mem_filter.mp hk).2
  have hproper : (⋂ k ∈ s, A k) ≠ Set.univ := by
    intro heq
    have hzA : (⟨z, hz⟩ : S) ∈ ⋂ k ∈ s, A k := heq ▸ Set.mem_univ _
    have hle : ballWeight p r w cstar ≤ ballWeight p r w z :=
      ballWeight_mono_of_le p r w hw fun k hk =>
        Metric.mem_closedBall.mp
          (Set.mem_iInter₂.mp hzA k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
    exact hzlt.not_ge hle
  obtain ⟨x, hx, j, hjs, hxj_front⟩ :=
    exists_frontier_member_of_closed_inter s A hclosed ⟨⟨cstar, hc⟩, hcA⟩ hproper
  have hx_opt : ∀ y, ballWeight p r w y ≤ ballWeight p r w (x : E) := by
    have hle : ballWeight p r w cstar ≤ ballWeight p r w (x : E) :=
      ballWeight_mono_of_le p r w hw fun k hk =>
        Metric.mem_closedBall.mp
          (Set.mem_iInter₂.mp hx k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
    exact fun y => (hopt y).trans hle
  have hxj_mem : x ∈ A j := Set.mem_iInter₂.mp hx j hjs
  have hxj_le : dist (x : E) (p j) ≤ r j := Metric.mem_closedBall.mp hxj_mem
  have hxj_eq : dist (x : E) (p j) = r j := by
    refine le_antisymm hxj_le ?_
    by_contra hnot
    have hlt : dist (x : E) (p j) < r j := lt_of_not_ge hnot
    let U : Set S := ((↑) : S → E) ⁻¹' Metric.ball (p j) (r j)
    have hU_open : IsOpen U := Metric.isOpen_ball.preimage continuous_subtype_val
    have hU_sub : U ⊆ A j := Set.preimage_mono Metric.ball_subset_closedBall
    have hxU : x ∈ U := Metric.mem_ball.mpr hlt
    have hx_int : x ∈ interior (A j) := interior_maximal hU_sub hU_open hxU
    exact (mem_frontier_iff_notMem_interior hxj_mem).mp hxj_front hx_int
  have hj_not_span : p j ∉ affineSpan ℝ (p '' (I : Set ι)) := by
    intro hj_span
    have hAj_univ : A j = Set.univ := by
      ext y
      refine ⟨fun _ => Set.mem_univ y, fun _ => Metric.mem_closedBall.mpr ?_⟩
      have hdist_eq : dist (y : E) (p j) = dist (x : E) (p j) :=
        dist_eq_of_mem_affineSpan p I
          (fun i hi => (y.2 i hi).trans (x.2 i hi).symm) hj_span
      exact hdist_eq.trans_le hxj_le
    rw [hAj_univ, frontier_univ] at hxj_front
    exact Set.notMem_empty _ hxj_front
  have hx_sec : (x : E) ∈ ballSection p r (insert j I) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiI
    · exact hxj_eq
    · exact x.2 i hiI
  exact ⟨j, hj_not_span, (x : E), hx_sec, hx_opt⟩

/-- T2c. A section of affinely independent sites is preconnected while
`|I| + 1 ≤ dim E`: it is empty, a point, or a sphere of dimension at
least one in an affine subspace. -/
theorem isPreconnected_ballSection [FiniteDimensional ℝ E] (p : ι → E) (r : ι → ℝ)
    (I : Finset ι) (hI : AffineIndependent ℝ (fun i : I => p i))
    (hcard : I.card + 1 ≤ Module.finrank ℝ E) :
    IsPreconnected (ballSection p r I) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · have huniv : ballSection p r ∅ = Set.univ := by
      ext c
      refine ⟨fun _ => Set.mem_univ c, fun _ i hi => (Finset.notMem_empty i hi).elim⟩
    rw [huniv]
    exact isPreconnected_univ
  rcases (ballSection p r I).eq_empty_or_nonempty with hSe | ⟨c0, hc0⟩
  · rw [hSe]
    exact isPreconnected_empty
  let sP : Set E := p '' (I : Set ι)
  let P : AffineSubspace ℝ E := affineSpan ℝ sP
  let V : Submodule ℝ E := vectorSpan ℝ sP
  let W : Submodule ℝ E := Vᗮ
  let h : E := V.starProjection (c0 - p i₀) + p i₀
  have hp_i₀ : p i₀ ∈ P :=
    mem_affineSpan ℝ (Set.mem_image_of_mem p (Finset.mem_coe.mpr hi₀))
  have hh_mem : h ∈ P := by
    have hv : V.starProjection (c0 - p i₀) +ᵥ p i₀ ∈ P :=
      vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan hp_i₀
        (V.starProjection_apply_mem (c0 - p i₀))
    rwa [vadd_eq_add] at hv
  have hc0_sub_h : c0 - h ∈ W := by
    rw [show c0 - h = (c0 - p i₀) - V.starProjection (c0 - p i₀) by dsimp only [h]; abel]
    exact V.sub_starProjection_mem_orthogonal (c0 - p i₀)
  let ρ : ℝ := ‖c0 - h‖
  have hS_eq : ballSection p r I = (fun v : W => h + (v : E)) '' Metric.sphere (0 : W) ρ := by
    ext c
    constructor
    · intro hc
      have hdiff (x : E) :
          dist c x ^ 2 - dist c0 x ^ 2 = ‖c‖ ^ 2 - ‖c0‖ ^ 2 - 2 * ⟪c - c0, x⟫_ℝ := by
        simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_left]
        ring
      have hV_le : V ≤ (ℝ ∙ (c - c0))ᗮ := by
        dsimp only [V]
        rw [vectorSpan_def]
        refine Submodule.span_le.mpr ?_
        intro u hu
        rw [Set.mem_vsub] at hu
        rcases hu with ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub,
          inner_sub_right]
        have hi_eq : dist c (p i) ^ 2 - dist c0 (p i) ^ 2 = 0 := by
          rw [hc i (Finset.mem_coe.mp hi), hc0 i (Finset.mem_coe.mp hi), sub_self]
        have hj_eq : dist c (p j) ^ 2 - dist c0 (p j) ^ 2 = 0 := by
          rw [hc j (Finset.mem_coe.mp hj), hc0 j (Finset.mem_coe.mp hj), sub_self]
        rw [hdiff] at hi_eq hj_eq
        linarith
      have hc_sub_c0 : c - c0 ∈ W :=
        (V.mem_orthogonal' (c - c0)).mpr fun u hu =>
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hV_le hu)
      have hc_sub_h : c - h ∈ W := by
        rw [show c - h = (c - c0) + (c0 - h) by abel]
        exact W.add_mem hc_sub_c0 hc0_sub_h
      have hdist_h : dist c h = dist c0 h :=
        dist_eq_of_mem_affineSpan p I
          (fun i hi => (hc i hi).trans (hc0 i hi).symm) hh_mem
      have hnorm_ch : ‖c - h‖ = ρ := by
        rw [← dist_eq_norm, hdist_h, dist_eq_norm]
      refine ⟨⟨c - h, hc_sub_h⟩, ?_, by show h + (c - h) = c; abel⟩
      rw [Metric.mem_sphere, dist_zero_right, ← Submodule.norm_coe]
      exact hnorm_ch
    · rintro ⟨v, hv, rfl⟩
      have hv_norm : ‖(v : E)‖ = ρ := by
        have hv' : dist v (0 : W) = ρ := Metric.mem_sphere.mp hv
        rwa [dist_zero_right, ← Submodule.norm_coe] at hv'
      intro i hi
      have hpi_mem : p i ∈ P :=
        mem_affineSpan ℝ (Set.mem_image_of_mem p (Finset.mem_coe.mpr hi))
      have hh_pi : h - p i ∈ V := by
        have hvsub : h -ᵥ p i ∈ V :=
          vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hh_mem hpi_mem
        rwa [vsub_eq_sub] at hvsub
      have h_ortho_v : ⟪h - p i, (v : E)⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal hh_pi v.2
      have h_ortho_c0 : ⟪h - p i, c0 - h⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal hh_pi hc0_sub_h
      have hsq : dist (h + (v : E)) (p i) ^ 2 = dist c0 (p i) ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm,
          show h + (v : E) - p i = (h - p i) + (v : E) by abel,
          show c0 - p i = (h - p i) + (c0 - h) by abel,
          sq, sq,
          norm_add_sq_eq_norm_sq_add_norm_sq_real h_ortho_v,
          norm_add_sq_eq_norm_sq_add_norm_sq_real h_ortho_c0,
          hv_norm]
      have hdist_eq : dist (h + (v : E)) (p i) = dist c0 (p i) :=
        le_antisymm
          ((sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq.le)
          ((sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq.ge)
      exact hdist_eq.trans (hc0 i hi)
  have : Nonempty I := ⟨⟨i₀, hi₀⟩⟩
  have hrange : Set.range (fun i : I => p i) = sP := by
    ext y
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, Finset.mem_coe.mpr hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, Finset.mem_coe.mp hi⟩, rfl⟩
  have hfinV : Module.finrank ℝ V + 1 = I.card := by
    have h1 := hI.finrank_vectorSpan_add_one
    rwa [hrange, Fintype.card_coe] at h1
  have hfinVW : Module.finrank ℝ V + Module.finrank ℝ W = Module.finrank ℝ E :=
    Submodule.finrank_add_finrank_orthogonal V
  have h1finW : 1 < Module.finrank ℝ W := by omega
  have h1rankW : 1 < Module.rank ℝ W := Module.one_lt_rank_of_one_lt_finrank h1finW
  rw [hS_eq]
  exact (isPreconnected_sphere h1rankW (0 : W) ρ).image
    (fun v : W => h + (v : E))
    ((continuous_subtype_val : Continuous (fun v : W => (v : E))).const_add h).continuousOn

/-- T4a. On a sphere of radius `ρ` about `h`, a closed ball test is a
closed halfspace test in the direction of the ball centre. -/
theorem dist_le_iff_inner (h v q : E) {ρ s : ℝ} (hv : ‖v‖ = ρ) (hs : 0 ≤ s) :
    dist (h + v) q ≤ s ↔ (ρ ^ 2 + ‖q - h‖ ^ 2 - s ^ 2) / 2 ≤ ⟪q - h, v⟫_ℝ := by
  rw [dist_eq_norm, show h + v - q = v - (q - h) by abel]
  have hsq : ‖v - (q - h)‖ ≤ s ↔ ‖v - (q - h)‖ ^ 2 ≤ s ^ 2 := by
    constructor
    · intro hle
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    · intro hle
      nlinarith [norm_nonneg (v - (q - h)), hs]
  rw [hsq, norm_sub_sq_real, hv, real_inner_comm v (q - h)]
  constructor <;> intro h <;> linarith

/-- T4b. Section coordinates. A nonempty section of `dim E - 2` affinely
independent sites is the image of the unit two-sphere under
`z ↦ h + ρ • L z` for a linear isometry `L`, and on it every ball test is a
closed cap test `β ≤ ⟪a, z⟫`. -/
theorem ballSection_caps [FiniteDimensional ℝ E] (p : ι → E) (r : ι → ℝ)
    (I : Finset ι) (hI : AffineIndependent ℝ (fun i : I => p i)) (hI0 : I.Nonempty)
    (hcard : I.card + 2 = Module.finrank ℝ E) (hne : (ballSection p r I).Nonempty) :
    ∃ (h : E) (ρ : ℝ) (L : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] E), 0 ≤ ρ ∧
      ballSection p r I = (fun z => h + ρ • L z) '' Metric.sphere 0 1 ∧
      ∀ (j : ι) (z : EuclideanSpace ℝ (Fin 3)), ‖z‖ = 1 → 0 ≤ r j →
        (dist (h + ρ • L z) (p j) ≤ r j ↔
          (ρ ^ 2 + ‖p j - h‖ ^ 2 - r j ^ 2) / 2 ≤
            ⟪ρ • (L.toContinuousLinearMap.adjoint (p j - h)), z⟫_ℝ) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hI0
  obtain ⟨c0, hc0⟩ := hne
  let sP : Set E := p '' (I : Set ι)
  let P : AffineSubspace ℝ E := affineSpan ℝ sP
  let V : Submodule ℝ E := vectorSpan ℝ sP
  let W : Submodule ℝ E := Vᗮ
  let h : E := V.starProjection (c0 - p i₀) + p i₀
  have hp_i₀ : p i₀ ∈ P :=
    mem_affineSpan ℝ (Set.mem_image_of_mem p (Finset.mem_coe.mpr hi₀))
  have hh_mem : h ∈ P := by
    have hv : V.starProjection (c0 - p i₀) +ᵥ p i₀ ∈ P :=
      vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan hp_i₀
        (V.starProjection_apply_mem (c0 - p i₀))
    rwa [vadd_eq_add] at hv
  have hc0_sub_h : c0 - h ∈ W := by
    rw [show c0 - h = (c0 - p i₀) - V.starProjection (c0 - p i₀) by dsimp only [h]; abel]
    exact V.sub_starProjection_mem_orthogonal (c0 - p i₀)
  let ρ : ℝ := ‖c0 - h‖
  have hρ : 0 ≤ ρ := norm_nonneg _
  have hS_eq : ballSection p r I = (fun v : W => h + (v : E)) '' Metric.sphere (0 : W) ρ := by
    ext c
    constructor
    · intro hc
      have hdiff (x : E) :
          dist c x ^ 2 - dist c0 x ^ 2 = ‖c‖ ^ 2 - ‖c0‖ ^ 2 - 2 * ⟪c - c0, x⟫_ℝ := by
        simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_left]
        ring
      have hV_le : V ≤ (ℝ ∙ (c - c0))ᗮ := by
        dsimp only [V]
        rw [vectorSpan_def]
        refine Submodule.span_le.mpr ?_
        intro u hu
        rw [Set.mem_vsub] at hu
        rcases hu with ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub,
          inner_sub_right]
        have hi_eq : dist c (p i) ^ 2 - dist c0 (p i) ^ 2 = 0 := by
          rw [hc i (Finset.mem_coe.mp hi), hc0 i (Finset.mem_coe.mp hi), sub_self]
        have hj_eq : dist c (p j) ^ 2 - dist c0 (p j) ^ 2 = 0 := by
          rw [hc j (Finset.mem_coe.mp hj), hc0 j (Finset.mem_coe.mp hj), sub_self]
        rw [hdiff] at hi_eq hj_eq
        linarith
      have hc_sub_c0 : c - c0 ∈ W :=
        (V.mem_orthogonal' (c - c0)).mpr fun u hu =>
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hV_le hu)
      have hc_sub_h : c - h ∈ W := by
        rw [show c - h = (c - c0) + (c0 - h) by abel]
        exact W.add_mem hc_sub_c0 hc0_sub_h
      have hdist_h : dist c h = dist c0 h :=
        dist_eq_of_mem_affineSpan p I
          (fun i hi => (hc i hi).trans (hc0 i hi).symm) hh_mem
      have hnorm_ch : ‖c - h‖ = ρ := by
        rw [← dist_eq_norm, hdist_h, dist_eq_norm]
      refine ⟨⟨c - h, hc_sub_h⟩, ?_, by show h + (c - h) = c; abel⟩
      rw [Metric.mem_sphere, dist_zero_right, ← Submodule.norm_coe]
      exact hnorm_ch
    · rintro ⟨v, hv, rfl⟩
      have hv_norm : ‖(v : E)‖ = ρ := by
        have hv' : dist v (0 : W) = ρ := Metric.mem_sphere.mp hv
        rwa [dist_zero_right, ← Submodule.norm_coe] at hv'
      intro i hi
      have hpi_mem : p i ∈ P :=
        mem_affineSpan ℝ (Set.mem_image_of_mem p (Finset.mem_coe.mpr hi))
      have hh_pi : h - p i ∈ V := by
        have hvsub : h -ᵥ p i ∈ V :=
          vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hh_mem hpi_mem
        rwa [vsub_eq_sub] at hvsub
      have h_ortho_v : ⟪h - p i, (v : E)⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal hh_pi v.2
      have h_ortho_c0 : ⟪h - p i, c0 - h⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal hh_pi hc0_sub_h
      have hsq : dist (h + (v : E)) (p i) ^ 2 = dist c0 (p i) ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm,
          show h + (v : E) - p i = (h - p i) + (v : E) by abel,
          show c0 - p i = (h - p i) + (c0 - h) by abel,
          sq, sq,
          norm_add_sq_eq_norm_sq_add_norm_sq_real h_ortho_v,
          norm_add_sq_eq_norm_sq_add_norm_sq_real h_ortho_c0,
          hv_norm]
      have hdist_eq : dist (h + (v : E)) (p i) = dist c0 (p i) :=
        le_antisymm
          ((sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq.le)
          ((sq_le_sq₀ dist_nonneg dist_nonneg).mp hsq.ge)
      exact hdist_eq.trans (hc0 i hi)
  have : Nonempty I := ⟨⟨i₀, hi₀⟩⟩
  have hrange : Set.range (fun i : I => p i) = sP := by
    ext y
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, Finset.mem_coe.mpr hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, Finset.mem_coe.mp hi⟩, rfl⟩
  have hfinV : Module.finrank ℝ V + 1 = I.card := by
    have h1 := hI.finrank_vectorSpan_add_one
    rwa [hrange, Fintype.card_coe] at h1
  have hfinVW : Module.finrank ℝ V + Module.finrank ℝ W = Module.finrank ℝ E :=
    Submodule.finrank_add_finrank_orthogonal V
  have hfinW3 : Module.finrank ℝ W = 3 := by omega
  let bW : OrthonormalBasis (Fin 3) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hfinW3)
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] W :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).equiv bW (Equiv.refl (Fin 3))
  let L : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] E :=
    W.subtypeₗᵢ.comp e.toLinearIsometry
  refine ⟨h, ρ, L, hρ, ?_, ?_⟩
  · rw [hS_eq]
    ext c
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv_norm : ‖(v : E)‖ = ρ := by
        have hv' : dist v (0 : W) = ρ := Metric.mem_sphere.mp hv
        rwa [dist_zero_right, ← Submodule.norm_coe] at hv'
      by_cases hρ0 : ρ = 0
      · have hv0 : v = 0 := by
          apply Subtype.ext
          exact norm_eq_zero.mp (by rw [hv_norm, hρ0])
        refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
        · rw [Metric.mem_sphere, dist_zero_right]
          exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 0
        · rw [hv0, hρ0]
          simp
      · have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
        let z0 : EuclideanSpace ℝ (Fin 3) := e.symm (ρ⁻¹ • v)
        refine ⟨z0, ?_, ?_⟩
        · rw [Metric.mem_sphere, dist_zero_right]
          have hz0 : ‖z0‖ = ‖ρ⁻¹ • v‖ := e.symm.norm_map (ρ⁻¹ • v)
          rw [hz0, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρpos)]
          have hvW : ‖v‖ = ρ := by
            simpa [← Submodule.norm_coe] using hv_norm
          rw [hvW]
          field_simp [hρ0]
        · have hz0v : e z0 = ρ⁻¹ • v := by
            simp [z0]
          have hLz : ρ • L z0 = (v : E) := by
            change ρ • ((e z0 : W) : E) = (v : E)
            rw [hz0v, ← Submodule.coe_smul, smul_smul, mul_inv_cancel₀ hρ0, one_smul]
          change h + ρ • L z0 = h + (v : E)
          rw [hLz]
    · rintro ⟨z, hz, rfl⟩
      have hz_norm : ‖z‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hz
      refine ⟨ρ • e z, ?_, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hρ, e.norm_map, hz_norm, mul_one]
      · change h + ((ρ • e z : W) : E) = h + ρ • ((e z : W) : E)
        rw [Submodule.coe_smul]
  · intro j z hz hrj
    have hv_norm : ‖ρ • L z‖ = ρ := by
      rw [norm_smul, L.norm_map, hz, mul_one, Real.norm_eq_abs, abs_of_nonneg hρ]
    rw [dist_le_iff_inner h (ρ • L z) (p j) hv_norm hrj]
    have hinner : ⟪p j - h, ρ • L z⟫_ℝ =
        ⟪ρ • (L.toContinuousLinearMap.adjoint (p j - h)), z⟫_ℝ := by
      rw [inner_smul_right, real_inner_comm (L z) (p j - h)]
      have hadj : ⟪L z, p j - h⟫_ℝ =
          ⟪z, L.toContinuousLinearMap.adjoint (p j - h)⟫_ℝ :=
        (ContinuousLinearMap.adjoint_inner_right L.toContinuousLinearMap z (p j - h)).symm
      rw [hadj, ← real_inner_comm z (L.toContinuousLinearMap.adjoint (p j - h)),
        inner_smul_left, starRingEnd_apply, star_trivial]
    rw [hinner]

private theorem affineIndependent_finset_insert {p : ι → E} {I : Finset ι} {j : ι}
    (hI : AffineIndependent ℝ (fun i : I => p i))
    (hj : p j ∉ affineSpan ℝ (p '' (I : Set ι))) :
    AffineIndependent ℝ (fun i : (insert j I : Finset ι) => p i) := by
  let e (S : Finset ι) : S ≃ (S : Set ι) :=
    { toFun := fun x => ⟨x.1, Finset.mem_coe.mpr x.2⟩
      invFun := fun x => ⟨x.1, Finset.mem_coe.mp x.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have hI_on : AffineIndepOn ℝ p (I : Set ι) :=
    (affineIndependent_equiv' (e I)
      (f := fun x : (I : Set ι) => p x) (g := fun i : I => p i) rfl).mp hI
  have hJ_on : AffineIndepOn ℝ p ((insert j I : Finset ι) : Set ι) := by
    rw [Finset.coe_insert]
    exact hI_on.insert hj
  exact (affineIndependent_equiv' (e (insert j I))
    (f := fun x : ((insert j I : Finset ι) : Set ι) => p x)
    (g := fun i : (insert j I : Finset ι) => p i) rfl).mpr hJ_on

/-- T3. Sufficient sections. Let `cand I` be any point of each nonempty
section with `1 ≤ |I| ≤ D - 3`, and a maximum-weight point of each nonempty
section with `|I| = D - 2`, for affinely independent `I`. Then some
candidate is a global optimum. -/
theorem sections_suffice [FiniteDimensional ℝ E] [Nonempty ι] (D : ℕ)
    (hD : Module.finrank ℝ E = D) (hD3 : 3 ≤ D)
    (p : ι → E) (r w : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (cand : Finset ι → E)
    (hsmall : ∀ I : Finset ι, AffineIndependent ℝ (fun i : I => p i) → 1 ≤ I.card →
      I.card + 3 ≤ D → (ballSection p r I).Nonempty → cand I ∈ ballSection p r I)
    (hlast : ∀ I : Finset ι, AffineIndependent ℝ (fun i : I => p i) → I.card + 2 = D →
      (ballSection p r I).Nonempty →
        cand I ∈ ballSection p r I ∧
          ∀ y ∈ ballSection p r I, ballWeight p r w y ≤ ballWeight p r w (cand I)) :
    ∃ I : Finset ι, AffineIndependent ℝ (fun i : I => p i) ∧ 1 ≤ I.card ∧
      I.card + 2 ≤ D ∧ ∀ y, ballWeight p r w y ≤ ballWeight p r w (cand I) := by
  have hstep : ∀ (k : ℕ) (I : Finset ι),
      D - 2 - I.card ≤ k →
      AffineIndependent ℝ (fun i : I => p i) →
      1 ≤ I.card →
      I.card + 2 ≤ D →
      (∃ cstar ∈ ballSection p r I, ∀ y, ballWeight p r w y ≤ ballWeight p r w cstar) →
      ∃ J : Finset ι, AffineIndependent ℝ (fun i : J => p i) ∧ 1 ≤ J.card ∧
        J.card + 2 ≤ D ∧ ∀ y, ballWeight p r w y ≤ ballWeight p r w (cand J) := by
    intro k
    induction k with
    | zero =>
      intro I hk hI_ind hI_ge1 hI_le ⟨cstar, hcstar, hopt⟩
      have hlast_eq : I.card + 2 = D := by omega
      have hcand := hlast I hI_ind hlast_eq ⟨cstar, hcstar⟩
      exact ⟨I, hI_ind, hI_ge1, hI_le, fun y => (hopt y).trans (hcand.2 cstar hcstar)⟩
    | succ k ih =>
      intro I hk hI_ind hI_ge1 hI_le ⟨cstar, hcstar, hopt⟩
      by_cases hlast_eq : I.card + 2 = D
      · have hcand := hlast I hI_ind hlast_eq ⟨cstar, hcstar⟩
        exact ⟨I, hI_ind, hI_ge1, hI_le, fun y => (hopt y).trans (hcand.2 cstar hcstar)⟩
      · have hsmall_le : I.card + 3 ≤ D := by omega
        have hz : cand I ∈ ballSection p r I :=
          hsmall I hI_ind hI_ge1 hsmall_le ⟨cstar, hcstar⟩
        by_cases hz_ge : ballWeight p r w cstar ≤ ballWeight p r w (cand I)
        · exact ⟨I, hI_ind, hI_ge1, hI_le, fun y => (hopt y).trans hz_ge⟩
        · have hzlt : ballWeight p r w (cand I) < ballWeight p r w cstar :=
            lt_of_not_ge hz_ge
          have hcard_finrank : I.card + 1 ≤ Module.finrank ℝ E := by omega
          have hS : IsPreconnected (ballSection p r I) :=
            isPreconnected_ballSection p r I hI_ind hcard_finrank
          obtain ⟨j, hj_not_span, x, hx_sec, hx_opt⟩ :=
            exists_new_tight_site p r w hw I hS hcstar hz hopt hzlt
          have hj_notMem : j ∉ I := by
            intro hjI
            exact hj_not_span
              (mem_affineSpan ℝ (Set.mem_image_of_mem p (Finset.mem_coe.mpr hjI)))
          have hJ_card : (insert j I).card = I.card + 1 :=
            Finset.card_insert_of_notMem hj_notMem
          have hJ_ind : AffineIndependent ℝ (fun i : (insert j I : Finset ι) => p i) :=
            affineIndependent_finset_insert hI_ind hj_not_span
          exact ih (insert j I) (by omega) hJ_ind (by omega) (by omega) ⟨x, hx_sec, hx_opt⟩
  have h1fin : 1 < Module.finrank ℝ E := by omega
  have : Nontrivial E :=
    (rank_pos_iff_nontrivial (R := ℝ)).mp
      (zero_lt_one.trans (Module.one_lt_rank_of_one_lt_finrank h1fin))
  obtain ⟨c, i₀, hi₀, hmax⟩ := exists_tight_ballWeight_max p r w hr hw
  let I₀ : Finset ι := {i₀}
  have hI₀_ind : AffineIndependent ℝ (fun i : I₀ => p i) :=
    affineIndependent_of_subsingleton ℝ _
  have hI₀_card : I₀.card = 1 := Finset.card_singleton i₀
  have hc_sec : c ∈ ballSection p r I₀ := by
    intro i hi
    rw [Finset.mem_singleton.mp hi]
    exact hi₀
  exact hstep (D - 2 - I₀.card) I₀ le_rfl hI₀_ind (by omega) (by omega) ⟨c, hc_sec, hmax⟩

end Lumii.BallSections
