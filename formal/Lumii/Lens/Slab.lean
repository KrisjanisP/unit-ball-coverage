import Mathlib

namespace Lumii.Lens

open Finset Matrix

/- In each Leibniz product exactly one entry is in the narrow column. -/
private theorem abs_det_lt_one {D : ℕ} (A : Matrix (Fin (D+1)) (Fin (D+1)) ℝ)
    (α : ℝ) (ha : 1 ≤ α)
    (hbound : ∀ i (j : Fin D), |A i j.succ| ≤ α)
    (hzero : ∀ i, |A i 0| < 1 / (((D+1).factorial : ℝ) * α^D)) :
    |A.det| < 1 := by
  have ha' : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hfac : 0 < ((D+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [Matrix.det_apply']
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  calc
    _ < ∑ _σ : Equiv.Perm (Fin (D+1)), 1 / ((D+1).factorial : ℝ) := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro σ _
      rw [abs_mul, abs_unit_intCast, one_mul, abs_prod, Fin.prod_univ_succ]
      have hprod : (∏ j : Fin D, |A (σ j.succ) j.succ|) ≤ α^D := by
        calc
          _ ≤ ∏ _j : Fin D, α :=
            prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hbound _ j)
          _ = α^D := by simp
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)) ?_
      rw [← lt_div_iff₀ (pow_pos ha' D), div_div]
      exact hzero _
    _ = 1 := by simp [Fintype.card_perm, nsmul_eq_mul, hfac.ne']

/-- Homogeneous integer rows in the strict slab form a singular square matrix. -/
theorem slab_det_eq_zero {D : ℕ} (A : Matrix (Fin (D+1)) (Fin (D+1)) ℤ)
    (hfirst : ∀ i, A i 0 = 1) (α : ℝ) (ha : 1 ≤ α)
    (hbound : ∀ i (j : Fin D), |(A i j.succ : ℝ)| ≤ α)
    (x : Fin D → ℝ)
    (hclose : ∀ i, |(∑ j : Fin D, (A i j.succ : ℝ) * x j) - 1| <
      1 / (((D+1).factorial : ℝ) * α^D)) :
    (A.map (fun z => (z : ℝ))).det = 0 := by
  let M := A.map (fun z => (z : ℝ))
  let c : Fin (D+1) → ℝ := Fin.cons 1 (-x)
  let B := M.updateCol 0 (fun k => ∑ i, c i • M k i)
  have hdet : B.det = M.det := by
    unfold B
    rw [Matrix.det_updateCol_sum]
    simp [c]
  have hsmall : |B.det| < 1 := by
    apply abs_det_lt_one B α ha
    · intro i j
      unfold B
      rw [Matrix.updateCol_ne (Fin.succ_ne_zero j)]
      exact hbound i j
    · intro i
      have hres : B i 0 = 1 - ∑ j : Fin D, (A i j.succ : ℝ) * x j := by
        simp [B, M, c, Fin.sum_univ_succ, hfirst, mul_comm, sub_eq_add_neg]
      rw [hres, abs_sub_comm]
      exact hclose i
  rw [hdet] at hsmall
  rw [← Int.cast_det]
  suffices A.det = 0 by simp [this]
  by_contra hn
  apply (not_le_of_gt hsmall)
  change (1 : ℝ) ≤ |(A.map (fun z => (z : ℝ))).det|
  rw [← Int.cast_det]
  exact_mod_cast Int.one_le_abs hn

/- A spanning family would contain a basis indexed by all the columns. -/
private theorem exists_perp_of_all_det_eq_zero {κ : Type} {n : ℕ}
    (r : κ → Fin n → ℝ)
    (hdet : ∀ a : Fin n → κ, (Matrix.of (r ∘ a)).det = 0) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ ∀ i, v ⬝ᵥ r i = 0 := by
  have hproper : Submodule.span ℝ (Set.range r) ≠ ⊤ := by
    intro htop
    obtain ⟨ι, a, -, hspan, hli⟩ := exists_linearIndependent' ℝ r
    let b := Module.Basis.mk hli (hspan.trans htop).ge
    let e := (Pi.basisFun ℝ (Fin n)).indexEquiv b
    let M := Matrix.of (r ∘ (a ∘ e))
    have hrow : LinearIndependent ℝ M.row := hli.comp e e.injective
    have hu : IsUnit M := Matrix.linearIndependent_row_iff_isUnit.mp hrow
    exact ((M.isUnit_iff_isUnit_det.mp hu).ne_zero) (hdet (a ∘ e))
  obtain ⟨f, hf, hmap⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top hproper.lt_top inferInstance
  obtain ⟨v, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective f
  refine ⟨v, fun hv => hf (by rw [hv, map_zero]), ?_⟩
  intro i
  change (dotProductEquiv ℝ (Fin n) v) (r i) = 0
  rw [← Submodule.mem_bot ℝ, ← hmap]
  exact ⟨r i, Submodule.subset_span (Set.mem_range_self i), rfl⟩

/-- All the source points whose translated rows meet the strict slab lie on
one affine hyperplane, even when there are fewer than `D+1` such points. -/
theorem slab_hyperplane {D : ℕ} (hD : 1 ≤ D) {ι : Type} (p : ι → Fin D → ℤ)
    (o : Fin D → ℤ) (J : Finset ι) (α : ℝ) (ha : 1 ≤ α)
    (hbound : ∀ i ∈ J, ∀ j, |((o j : ℝ) - p i j)| ≤ α)
    (x : Fin D → ℝ)
    (hclose : ∀ i ∈ J, |(∑ j, ((o j : ℝ) - p i j) * x j) - 1| <
      1 / (((D+1).factorial : ℝ) * α^D)) :
    ∃ (b : Fin D → ℝ) (γ : ℝ), b ≠ 0 ∧ ∀ i ∈ J, ∑ j, b j * (p i j : ℝ) = γ := by
  rcases J.eq_empty_or_nonempty with hJ | ⟨i₀, hi₀⟩
  · refine ⟨fun _ => 1, 0, fun h => ?_, by simp [hJ]⟩
    exact one_ne_zero (congrFun h ⟨0, hD⟩)
  let z : J → Fin (D+1) → ℤ := fun i => Fin.cons 1 (o - p i)
  let r : J → Fin (D+1) → ℝ := fun i j => z i j
  have hdet : ∀ a : Fin (D+1) → J, (Matrix.of (r ∘ a)).det = 0 := by
    intro a
    let A := Matrix.of (z ∘ a)
    apply slab_det_eq_zero A _ α ha _ x
    · intro i
      simpa [A, z] using hclose (a i) (a i).property
    · intro i
      simp [A, z]
    · intro i j
      simpa [A, z] using hbound (a i) (a i).property j
  obtain ⟨v, hv, hperp⟩ := exists_perp_of_all_det_eq_zero r hdet
  let b : Fin D → ℝ := fun j => v j.succ
  have hrow (i : J) : v 0 + ∑ j, b j * ((o j : ℝ) - p i j) = 0 := by
    simpa [dotProduct, Fin.sum_univ_succ, r, z, b] using hperp i
  refine ⟨b, v 0 + ∑ j, b j * (o j : ℝ), ?_, ?_⟩
  · intro hb
    apply hv
    funext j
    refine Fin.cases ?_ (fun k => congrFun hb k) j
    simpa [hb] using hrow ⟨i₀, hi₀⟩
  · intro i hi
    have h := hrow ⟨i, hi⟩
    simp only [mul_sub, sum_sub_distrib, ← add_sub_assoc, sub_eq_zero] at h
    exact h.symm

end Lumii.Lens
