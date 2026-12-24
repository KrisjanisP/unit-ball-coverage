import Lumii.Lens.Sites
import Lumii.Lens.Slab
import Lumii.Lens.Coefficients

/-! Hyperplane incidence encoded by closed unit-ball coverage of rational sites. -/

namespace Lumii.Lens

open Finset
open scoped InnerProductSpace

noncomputable section

/-- The labelled points lie in a common affine hyperplane. -/
def coplanar {D : ℕ} {ι : Type} (p : ι → Fin D → ℤ) (I : Finset ι) : Prop :=
  ∃ (b : Fin D → ℝ) (γ : ℝ), b ≠ 0 ∧ ∀ i ∈ I, ∑ j, b j * (p i j : ℝ) = γ

/-- The largest number of labels on a hyperplane. -/
def incidence {D : ℕ} {ι : Type} [Fintype ι] (p : ι → Fin D → ℤ) : ℕ := by
  classical
  exact (univ.powerset.filter (coplanar p)).sup Finset.card

theorem incidence_spec {D : ℕ} (hd : 2 ≤ D) {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → Fin D → ℤ) :
    (∃ I, coplanar p I ∧ I.card = incidence p) ∧
      ∀ J, coplanar p J → J.card ≤ incidence p := by
  classical
  let S := univ.powerset.filter (coplanar p)
  have mem (I : Finset ι) : I ∈ S ↔ coplanar p I := by simp [S]
  have hS : S.Nonempty := by
    refine ⟨∅, (mem ∅).mpr ⟨fun _ => 1, 0, fun h => ?_, by simp⟩⟩
    exact one_ne_zero (congrFun h ⟨0, by omega⟩)
  obtain ⟨I, hi, he⟩ := S.exists_mem_eq_sup hS Finset.card
  exact ⟨⟨I, (mem I).mp hi, he.symm⟩, fun J hJ => le_sup ((mem J).mpr hJ)⟩

/-- The rational sites, viewed in real Euclidean space. -/
def targets {D : ℕ} (hd : 2 ≤ D) {ι : Type} (U : ℕ) (p : ι → Fin D → ℤ)
    (t : ι × Bool) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun j => (site hd U (p t.1) t.2 j : ℝ))

private theorem shifted_inner {D : ℕ} (τ : ℕ) (p : Fin D → ℤ)
    (x : EuclideanSpace ℝ (Fin D)) :
    ⟪vec (normal τ p), x⟫_ℝ = ∑ j, ((shift D τ j : ℝ) - p j) * x j := by
  simpa only [WithLp.toLp_ofLp, normal, Pi.sub_apply, Int.cast_sub] using
    vec_inner (normal τ p) x.ofLp

private theorem coord_norm_le {D K : ℕ} (hd : 2 ≤ D) (x : Fin D → ℝ)
    (hx : ∀ j, |x j| ≤ (K : ℝ)) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin D))‖ ≤ (D : ℝ) * K := by
  have hD : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow]
  calc
    _ ≤ ∑ _j : Fin D, (K : ℝ)^2 :=
      sum_le_sum fun j _ => sq_le_sq.mpr ((hx j).trans (le_abs_self _))
    _ = (D : ℝ) * (K : ℝ)^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ hD (by decide)) (sq_nonneg _)

/-- Every coplanar subset admits a common incident point within reach of all feet. -/
private theorem common_witness {D U : ℕ} (hd : 2 ≤ D) (hU : 2 ≤ U) {ι : Type}
    (p : ι → Fin D → ℤ) (hp : ∀ i j, |p i j| ≤ (U : ℤ)) (I : Finset ι)
    (hI : coplanar p I) :
    ∃ x : EuclideanSpace ℝ (Fin D),
      (∀ i ∈ I, ⟪vec (normal (base D U) (p i)), x⟫_ℝ = 1) ∧
      ‖x‖ + 1 ≤ (reachScale D U : ℝ) := by
  obtain ⟨_, ht, _, hB, hreach, _⟩ := scale_bounds hd hU
  rcases I.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, by simp, ?_⟩
    rw [norm_zero, zero_add]
    exact_mod_cast (show 1 ≤ reachScale D U by omega)
  obtain ⟨x, hx, hi⟩ := witness_of_coeff ht p I
    (bounded_coeff p I hne U hU (fun i _ => hp i) hI)
  refine ⟨WithLp.toLp 2 x, fun i h => ?_, ?_⟩
  · rw [shifted_inner]
    exact hi i h
  · exact (add_le_add_left (coord_norm_le hd x hx) 1).trans (by exact_mod_cast hreach)

/-- The optimal score is the number of input points plus their maximum hyperplane
incidence. Every optimal centre recovers a maximizing set from the doubled pairs. -/
theorem encoding {D U : ℕ} (hd : 2 ≤ D) (hU : 2 ≤ U) {ι : Type} [Fintype ι]
    [DecidableEq ι] (p : ι → Fin D → ℤ) (hp : ∀ i j, |p i j| ≤ (U : ℤ))
    (hin : Function.Injective p) :
    let q := targets hd U p
    let H := incidence p
    Function.Injective q ∧ (∃ y, hits q y = Fintype.card ι + H) ∧
      (∀ y, hits q y ≤ Fintype.card ι + H) ∧
      ∀ y, hits q y = Fintype.card ι + H →
        (doubles q y).card = H ∧ coplanar p (doubles q y) ∧
          ∀ i, ∃ s, dist y (q (i, s)) ≤ 1 := by
  intro q H
  let n (i : ι) := normal (base D U) (p i)
  let a (i : ι) := vec (n i)
  let u (i : ι) := foot (n i)
  let l (i : ι) : ℝ := displacement hd U (n i)
  let α : ℝ := 2 * (base D U : ℝ)^D
  have hq : q = fun t : ι × Bool => endpoint (radius D U) (u t.1) (a t.1) (l t.1) t.2 :=
    funext fun t => site_cast hd U (p t.1) t.2
  rw [hq]
  have hb (i : ι) := site_bounds hd hU (p i) (hp i)
  have hu (i : ι) : ⟪a i, u i⟫_ℝ = 1 := (hb i).2.1
  have hl (i : ι) : 0 < l i := (hb i).2.2.2.1
  constructor
  · refine endpoint_injective (radius_pos hd hU) ?_ hu (fun _ => rfl) hl
      (fun i => (hb i).2.2.2.2.1) ?_
    · intro i j he
      apply hin
      apply (sub_right_inj (a := shift D (base D U))).mp
      funext k
      exact Int.cast_injective (α := ℝ) (congrArg (fun x : EuclideanSpace ℝ (Fin D) => x k) he)
    · intro i j
      obtain ⟨x, hx, _⟩ := common_witness hd hU p hp {i, j} (pair_hyperplane hd p i j)
      exact ⟨x, hx i (by simp), hx j (by simp)⟩
  · obtain ⟨⟨I, hI, hcard⟩, hmax⟩ := incidence_spec hd p
    refine scoring (ε := 1 / (((D+1).factorial : ℝ) * α^D)) (radius_pos hd hU) hl hu
      hcard hmax ?_ (fun i => (hb i).2.2.2.2.2.2) ?_
    · obtain ⟨x, hx, hnorm⟩ := common_witness hd hU p hp I hI
      refine ⟨x, hx, fun i => ?_⟩
      have hdist : ‖x - u i‖ ≤ (reachScale D U : ℝ) :=
        (norm_sub_le x (u i)).trans ((add_le_add le_rfl (hb i).2.2.1).trans hnorm)
      exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hdist).trans (hb i).2.2.2.2.2.1
    · intro x J hclose
      have ht : 2 ≤ base D U := (scale_bounds hd hU).2.2.1
      have ht' : 1 ≤ (base D U : ℝ) := by exact_mod_cast (show 1 ≤ base D U by omega)
      have hα : 1 ≤ α := one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ ht')
      refine slab_hyperplane (by omega) p (shift D (base D U)) J α hα ?_ x.ofLp ?_
      · intro i _ j
        simpa only [normal, Pi.sub_apply, Int.cast_sub] using (hb i).1 j
      · intro i hi
        rw [← shifted_inner]
        exact hclose i hi

end

end Lumii.Lens
