import Lumii.BallSections
import Lumii.CapTransfer

/-!
Weighted placement in fixed dimension D >= 3 from an exact weighted
planar circle solver, by composing sufficient sections with the cap
transfer theorem.
-/

open scoped InnerProductSpace
open Lumii.BallSections Lumii.CapTransfer Lumii.SphereChart

namespace Lumii.WeightedPlacement

noncomputable section

set_option linter.unusedSectionVars false

lemma ballWeight_eq_capWeight
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → E) (r w : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (I : Finset ι) (hI : AffineIndependent ℝ (fun i : I => p i)) (hI0 : I.Nonempty)
    (hcard : I.card + 2 = Module.finrank ℝ E) (hne : (ballSection p r I).Nonempty)
    (h : E) (ρ : ℝ) (L : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] E) (hρ : 0 ≤ ρ)
    (hcap : ∀ (j : ι) (z : EuclideanSpace ℝ (Fin 3)), ‖z‖ = 1 → 0 ≤ r j →
      (dist (h + ρ • L z) (p j) ≤ r j ↔
        (ρ ^ 2 + ‖p j - h‖ ^ 2 - r j ^ 2) / 2 ≤
          ⟪ρ • (L.toContinuousLinearMap.adjoint (p j - h)), z⟫_ℝ))
    {z : EuclideanSpace ℝ (Fin 3)} (hz : ‖z‖ = 1) :
    ballWeight p r w (h + ρ • L z) =
      capWeight (fun j => ρ • (L.toContinuousLinearMap.adjoint (p j - h)))
        (fun j => (ρ ^ 2 + ‖p j - h‖ ^ 2 - r j ^ 2) / 2) w z := by
  classical
  unfold ballWeight capWeight
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hd : dist (h + ρ • L z) (p j) ≤ r j
  · have hc : (ρ ^ 2 + ‖p j - h‖ ^ 2 - r j ^ 2) / 2 ≤
        ⟪ρ • (L.toContinuousLinearMap.adjoint (p j - h)), z⟫_ℝ :=
      (hcap j z hz (hr j)).mp hd
    rw [ite_eq_left hd, ite_eq_left hc]
  · have hc : ¬ ((ρ ^ 2 + ‖p j - h‖ ^ 2 - r j ^ 2) / 2 ≤
        ⟪ρ • (L.toContinuousLinearMap.adjoint (p j - h)), z⟫_ℝ) :=
      fun h' => hd ((hcap j z hz (hr j)).mpr h')
    rw [ite_eq_right hd, ite_eq_right hc]

lemma exists_last_section_maximizer
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane)
    (hsolve : ExactOnWeightedCircles solve)
    (p : ι → E) (r w : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (I : Finset ι) (hI : AffineIndependent ℝ (fun i : I => p i)) (hI0 : I.Nonempty)
    (hcard : I.card + 2 = Module.finrank ℝ E) (hne : (ballSection p r I).Nonempty) :
    ∃ y ∈ ballSection p r I,
      ∀ z ∈ ballSection p r I, ballWeight p r w z ≤ ballWeight p r w y := by
  classical
  obtain ⟨h, ρ, L, hρ, hS, hcap⟩ :=
    ballSection_caps p r I hI hI0 hcard hne
  let A : ι → EuclideanSpace ℝ (Fin 3) :=
    fun j => ρ • (L.toContinuousLinearMap.adjoint (p j - h))
  let B : ι → ℝ := fun j => (ρ ^ 2 + ‖p j - h‖ ^ 2 - r j ^ 2) / 2
  let zstar : EuclideanSpace ℝ (Fin 3) :=
    capSolve solve A B w
  have hcapSpec := cap_solver_from_planar_solver solve hsolve A B w hw
  obtain ⟨hzstar_unit, hzstar_max⟩ := hcapSpec
  let y : E := h + ρ • L zstar
  have hy_mem : y ∈ ballSection p r I := by
    rw [hS]
    refine ⟨zstar, ?_, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact hzstar_unit
  refine ⟨y, hy_mem, ?_⟩
  intro z hz
  rw [hS] at hz
  rcases hz with ⟨z0, hz0_mem, rfl⟩
  have hz0_unit : ‖z0‖ = 1 := by
    have h := hz0_mem
    rw [Metric.mem_sphere, dist_zero_right] at h
    exact h
  have hscore_z : ballWeight p r w (h + ρ • L z0) = capWeight A B w z0 :=
    ballWeight_eq_capWeight p r w hr I hI hI0 hcard hne h ρ L hρ hcap hz0_unit
  have hscore_y : ballWeight p r w (h + ρ • L zstar) = capWeight A B w zstar :=
    ballWeight_eq_capWeight p r w hr I hI hI0 hcard hne h ρ L hρ hcap hzstar_unit
  rw [hscore_z, hscore_y]
  exact hzstar_max z0 hz0_unit

noncomputable def sectionCand
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane)
    (hsolve : ExactOnWeightedCircles solve)
    (p : ι → E) (r w : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (I : Finset ι) : E := by
  classical
  exact if hne : (ballSection p r I).Nonempty then
    if hlast : I.Nonempty ∧ I.card + 2 = Module.finrank ℝ E ∧
        AffineIndependent ℝ (fun i : I => p i) then
      (exists_last_section_maximizer solve hsolve p r w hr hw I
        hlast.2.2 hlast.1 hlast.2.1 hne).choose
    else Classical.choose hne
  else 0

lemma sectionCand_mem_small
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane)
    (hsolve : ExactOnWeightedCircles solve)
    (p : ι → E) (r w : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (I : Finset ι) (hI : AffineIndependent ℝ (fun i : I => p i))
    (hsmall : I.card + 3 ≤ Module.finrank ℝ E) (hne : (ballSection p r I).Nonempty) :
    sectionCand solve hsolve p r w hr hw I ∈ ballSection p r I := by
  classical
  unfold sectionCand
  rw [dite_eq_left hne]
  have hlast_false : ¬ (I.Nonempty ∧ I.card + 2 = Module.finrank ℝ E ∧
      AffineIndependent ℝ (fun i : I => p i)) := by
    rintro ⟨_, hcard, _⟩
    omega
  rw [dite_eq_right hlast_false]
  exact Classical.choose_spec hne

lemma sectionCand_spec_last
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane)
    (hsolve : ExactOnWeightedCircles solve)
    (p : ι → E) (r w : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (I : Finset ι) (hI : AffineIndependent ℝ (fun i : I => p i))
    (hI0 : I.Nonempty) (hcard : I.card + 2 = Module.finrank ℝ E)
    (hne : (ballSection p r I).Nonempty) :
    sectionCand solve hsolve p r w hr hw I ∈ ballSection p r I ∧
      ∀ z ∈ ballSection p r I,
        ballWeight p r w z ≤ ballWeight p r w (sectionCand solve hsolve p r w hr hw I) := by
  classical
  unfold sectionCand
  rw [dite_eq_left hne]
  have hlast : I.Nonempty ∧ I.card + 2 = Module.finrank ℝ E ∧
      AffineIndependent ℝ (fun i : I => p i) := ⟨hI0, hcard, hI⟩
  rw [dite_eq_left hlast]
  have hs := (exists_last_section_maximizer solve hsolve p r w hr hw I hI hI0 hcard hne).choose_spec
  exact hs

theorem weighted_placement_of_planar
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane)
    (hsolve : ExactOnWeightedCircles solve)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : ℕ) (hD : Module.finrank ℝ E = D) (hD3 : 3 ≤ D)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → E) (r w : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i) :
    ∃ c : E, ∀ y : E, ballWeight p r w y ≤ ballWeight p r w c := by
  classical
  by_cases hne : Nonempty ι
  · haveI := hne
    let cand := sectionCand solve hsolve p r w hr hw
    have hsmall : ∀ I : Finset ι,
        AffineIndependent ℝ (fun i : I => p i) → 1 ≤ I.card → I.card + 3 ≤ D →
          (ballSection p r I).Nonempty →
          cand I ∈ ballSection p r I := by
      intro I hI _ hcard hsec
      have hcard' : I.card + 3 ≤ Module.finrank ℝ E := by omega
      exact sectionCand_mem_small solve hsolve p r w hr hw I hI hcard' hsec
    have hlast : ∀ I : Finset ι,
        AffineIndependent ℝ (fun i : I => p i) → I.card + 2 = D →
          (ballSection p r I).Nonempty →
          cand I ∈ ballSection p r I ∧
            ∀ y ∈ ballSection p r I, ballWeight p r w y ≤ ballWeight p r w (cand I) := by
      intro I hI hcard hsec
      have hcard' : I.card + 2 = Module.finrank ℝ E := by omega
      have hI0 : I.Nonempty := by
        apply Finset.card_pos.mp
        omega
      exact sectionCand_spec_last solve hsolve p r w hr hw I hI hI0 hcard' hsec
    obtain ⟨I, hIind, _, _, hmax⟩ :=
      sections_suffice D hD hD3 p r w hr hw cand hsmall hlast
    exact ⟨cand I, hmax⟩
  · haveI : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨0, fun y => ?_⟩
    simp [ballWeight]

lemma ballWeight_unit_eq_circleScore_plane
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type} [Fintype ι]
    (e : Plane ≃ₗᵢ[ℝ] E) (p : ι → E) (w : ι → ℝ) (x : Plane) :
    ballWeight p (fun _ => 1) w (e x) =
      circleScore (fun i => e.symm (p i)) (fun _ => 1) w (fun _ => 0) x := by
  classical
  unfold ballWeight circleScore
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hp : e (e.symm (p i)) = p i := e.apply_symm_apply _
  have hd : dist (e x) (p i) = dist x (e.symm (p i)) := by
    calc
      dist (e x) (p i) = dist (e x) (e (e.symm (p i))) :=
        congrArg (dist (e x)) hp.symm
      _ = dist x (e.symm (p i)) := e.dist_map x (e.symm (p i))
  have hsq : dist x (e.symm (p i)) ≤ 1 ↔
      ‖x - e.symm (p i)‖ ^ 2 ≤ 1 := by
    rw [dist_eq_norm]
    constructor
    · intro h
      nlinarith [norm_nonneg (x - e.symm (p i)), h]
    · intro h
      nlinarith [norm_nonneg (x - e.symm (p i)), h]
  by_cases hc : dist (e x) (p i) ≤ 1
  · have hc' : ‖x - e.symm (p i)‖ ^ 2 ≤ 1 := hsq.mp (by rwa [hd] at hc)
    rw [ite_eq_left hc, ite_eq_left hc']
    simp
  · have hc' : ¬ ‖x - e.symm (p i)‖ ^ 2 ≤ 1 := by
      intro h
      exact hc (by rw [hd]; exact hsq.mpr h)
    rw [ite_eq_right hc, ite_eq_right hc']
    simp

theorem unit_ball_placement_D2
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane)
    (hsolve : ExactOnWeightedCircles solve)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hrank : Module.finrank ℝ E = 2)
    {ι : Type} [Fintype ι] (p : ι → E) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ c : E, ∀ y : E, ballWeight p (fun _ => 1) w y ≤
      ballWeight p (fun _ => 1) w c := by
  classical
  let bE : OrthonormalBasis (Fin 2) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr hrank)
  let e : Plane ≃ₗᵢ[ℝ] E :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).equiv bE (Equiv.refl (Fin 2))
  let ctr : ι → Plane := fun i => e.symm (p i)
  let xstar : Plane := solve ctr (fun _ => 1) w (fun _ => 0)
  refine ⟨e xstar, fun y => ?_⟩
  let x := e.symm y
  have hy : e x = y := e.apply_symm_apply y
  rw [← hy]
  rw [ballWeight_unit_eq_circleScore_plane e p w x,
    ballWeight_unit_eq_circleScore_plane e p w xstar]
  exact hsolve ctr (fun _ => 1) w (fun _ => 0)
    (by intro i; norm_num) (by intro i; exact ⟨hw i, le_rfl⟩) x

theorem unit_ball_placement_of_planar
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane)
    (hsolve : ExactOnWeightedCircles solve)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : ℕ) (hD : Module.finrank ℝ E = D) (hD2 : 2 ≤ D)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → E) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ c : E, ∀ y : E,
      ballWeight p (fun _ => 1) w y ≤ ballWeight p (fun _ => 1) w c := by
  classical
  by_cases hD2eq : D = 2
  · have hrank : Module.finrank ℝ E = 2 := hD.trans hD2eq
    exact unit_ball_placement_D2 solve hsolve hrank p w hw
  · have hD3 : 3 ≤ D := by omega
    exact weighted_placement_of_planar solve hsolve D hD hD3 p (fun _ => 1) w
      (fun _ => by norm_num) hw

/-! ### Discharging the planar solver hypothesis with the finite scan -/

lemma circleScore_eq_groupedRealScore
    {ι : Type} [Fintype ι] (center : ι → Plane) (q inside outside : ι → ℝ) (x : Plane) :
    circleScore center q inside outside x =
      PlanarCandidates.realScore
        (Finset.univ.image (fun i => (center i, q i)))
        (fun k => ∑ i ∈ Finset.univ.filter (fun i => (center i, q i) = k), inside i)
        (fun k => ∑ i ∈ Finset.univ.filter (fun i => (center i, q i) = k), outside i) x := by
  classical
  unfold circleScore PlanarCandidates.realScore
  let key : ι → Plane × ℝ := fun i => (center i, q i)
  let S : Finset (Plane × ℝ) := Finset.univ.image key
  change (∑ i, ((if ‖x - center i‖ ^ 2 ≤ q i then inside i else 0) +
      (if q i ≤ ‖x - center i‖ ^ 2 then outside i else 0))) =
    ∑ k ∈ S,
      ((if ‖x - k.1‖ ^ 2 ≤ k.2 then
          (∑ i ∈ Finset.univ.filter (fun i => key i = k), inside i) else 0) +
        (if k.2 ≤ ‖x - k.1‖ ^ 2 then
          (∑ i ∈ Finset.univ.filter (fun i => key i = k), outside i) else 0))
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := key)
    (fun i _ => Finset.mem_image_of_mem key (Finset.mem_univ i))]
  apply Finset.sum_congr rfl
  intro k hk
  have hfiber : ∀ i ∈ Finset.univ.filter (fun i => key i = k),
      center i = k.1 ∧ q i = k.2 := by
    intro i hi
    have he : key i = k := (Finset.mem_filter.mp hi).2
    simpa [key, Prod.ext_iff] using he
  have hsum1 :
      (∑ i ∈ Finset.univ.filter (fun i => key i = k),
        (if ‖x - center i‖ ^ 2 ≤ q i then inside i else 0)) =
      (if ‖x - k.1‖ ^ 2 ≤ k.2 then
        ∑ i ∈ Finset.univ.filter (fun i => key i = k), inside i else 0) := by
    by_cases h₁ : ‖x - k.1‖ ^ 2 ≤ k.2
    · rw [ite_eq_left h₁]
      apply Finset.sum_congr rfl
      intro i hi
      have hc := hfiber i hi
      rw [ite_eq_left (by simpa [hc.1, hc.2] using h₁)]
    · rw [ite_eq_right h₁]
      apply Finset.sum_eq_zero
      intro i hi
      have hc := hfiber i hi
      rw [ite_eq_right (by simpa [hc.1, hc.2] using h₁)]
  have hsum2 :
      (∑ i ∈ Finset.univ.filter (fun i => key i = k),
        (if q i ≤ ‖x - center i‖ ^ 2 then outside i else 0)) =
      (if k.2 ≤ ‖x - k.1‖ ^ 2 then
        ∑ i ∈ Finset.univ.filter (fun i => key i = k), outside i else 0) := by
    by_cases h₂ : k.2 ≤ ‖x - k.1‖ ^ 2
    · rw [ite_eq_left h₂]
      apply Finset.sum_congr rfl
      intro i hi
      have hc := hfiber i hi
      rw [ite_eq_left (by simpa [hc.1, hc.2] using h₂)]
    · rw [ite_eq_right h₂]
      apply Finset.sum_eq_zero
      intro i hi
      have hc := hfiber i hi
      rw [ite_eq_right (by simpa [hc.1, hc.2] using h₂)]
  rw [← hsum1, ← hsum2, ← Finset.sum_add_distrib]

noncomputable def indexedPlanarSolve {ι : Type} [Fintype ι]
    (center : ι → Plane) (q inside outside : ι → ℝ) : Plane := by
  classical
  let key : ι → Plane × ℝ := fun i => (center i, q i)
  let S : Finset (Plane × ℝ) := Finset.univ.image key
  let wi : Plane × ℝ → ℝ := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i => key i = k), inside i
  let wo : Plane × ℝ → ℝ := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i => key i = k), outside i
  exact PlanarCandidates.bestOn S (PlanarCandidates.realScore S wi wo)

theorem indexedPlanarSolve_spec :
    ExactOnWeightedCircles
      (fun {ι : Type} [Fintype ι] (center : ι → Plane) (q inside outside : ι → ℝ) =>
        indexedPlanarSolve center q inside outside) := by
  intro ι _ center q inside outside hpos hn x
  classical
  let key : ι → Plane × ℝ := fun i => (center i, q i)
  let S : Finset (Plane × ℝ) := Finset.univ.image key
  let wi : Plane × ℝ → ℝ := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i => key i = k), inside i
  let wo : Plane × ℝ → ℝ := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i => key i = k), outside i
  have hSpos : ∀ k ∈ S, 0 < k.2 := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    exact hpos i
  have hnS : ∀ k ∈ S, 0 ≤ wi k ∧ 0 ≤ wo k := by
    intro k hk
    constructor <;>
      apply Finset.sum_nonneg <;>
      intro i hi
    · exact (hn i).1
    · exact (hn i).2
  have hspec := PlanarCandidates.real_solver_spec S hSpos wi wo hnS
  have hx := circleScore_eq_groupedRealScore center q inside outside x
  have hs := circleScore_eq_groupedRealScore center q inside outside
    (indexedPlanarSolve center q inside outside)
  rw [hx, hs]
  change (PlanarCandidates.realScore S wi wo) x ≤
    (PlanarCandidates.realScore S wi wo)
      (PlanarCandidates.bestOn S (PlanarCandidates.realScore S wi wo))
  exact hspec.2 x

theorem unit_ball_placement_main
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : ℕ) (hD : Module.finrank ℝ E = D) (hD2 : 2 ≤ D)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → E) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ c : E, ∀ y : E,
      ballWeight p (fun _ => 1) w y ≤ ballWeight p (fun _ => 1) w c :=
  unit_ball_placement_of_planar
    (fun {ι : Type} [Fintype ι] center q inside outside =>
      indexedPlanarSolve center q inside outside)
    indexedPlanarSolve_spec D hD hD2 p w hw

theorem unit_ball_placement_result
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : ℕ) (hD : Module.finrank ℝ E = D) (hD2 : 2 ≤ D)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → E) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ (c : E) (I : Finset ι),
      (∀ j, j ∈ I ↔ dist c (p j) ≤ 1) ∧
      (∀ y : E, ballWeight p (fun _ => 1) w y ≤ ∑ j ∈ I, w j) := by
  obtain ⟨c, hmax⟩ := unit_ball_placement_main D hD hD2 p w hw
  refine ⟨c, Finset.univ.filter (fun j => dist c (p j) ≤ 1), ?_, ?_⟩
  · intro j
    simp
  · intro y
    have h := hmax y
    have hscore : ballWeight p (fun _ => 1) w c =
        ∑ j ∈ Finset.univ.filter (fun j => dist c (p j) ≤ 1), w j := rfl
    rwa [hscore] at h

end
end Lumii.WeightedPlacement
