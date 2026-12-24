import Mathlib

/-!
Integer certificates for incidence. Complete a basis of the homogeneous
rows by coordinate vectors. A cofactor column for any added row gives the
certificate even if the original rows have rank much smaller than `D`.
-/

namespace Lumii.Lens

open Finset Matrix

private theorem adjugate_bound {D U : ℕ} (M : Matrix (Fin (D+1)) (Fin (D+1)) ℤ)
    (hM : ∀ i j, |M i j| ≤ (U : ℤ)) (i j : Fin (D+1)) :
    |M.adjugate i j| ≤ ((D.factorial * U ^ D : ℕ) : ℤ) := by
  rw [adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, Matrix.det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin D), (U : ℤ)^D := by
      refine sum_le_sum fun σ _ => ?_
      rw [abs_mul, abs_unit_intCast, one_mul, abs_prod]
      refine le_trans (b := ∏ _c : Fin D, (U : ℤ)) ?_ (by simp)
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => hM _ _)
    _ = _ := by simp [Fintype.card_perm]

/-- Every nonempty subset of integer sites lying on a proper hyperplane
lies on one with a bounded nonzero integer normal and integer offset. -/
theorem bounded_coeff {D : ℕ} {ι : Type} (p : ι → Fin D → ℤ)
    (J : Finset ι) (hJ : J.Nonempty) (U : ℕ) (hU : 2 ≤ U)
    (hp : ∀ i ∈ J, ∀ j, |p i j| ≤ (U : ℤ))
    (h : ∃ (b : Fin D → ℝ) (γ : ℝ), b ≠ 0 ∧ ∀ i ∈ J, ∑ j, b j * (p i j : ℝ) = γ) :
    ∃ (b : Fin D → ℤ) (γ : ℤ), b ≠ 0 ∧ |γ| ≤ ((D.factorial * U ^ D : ℕ) : ℤ) ∧
      (∀ j, |b j| ≤ ((D.factorial * U ^ D : ℕ) : ℤ)) ∧
      ∀ i ∈ J, ∑ j, b j * p i j = γ := by
  classical
  let z : ι → Fin (D+1) → ℤ := fun i => Fin.cons 1 (p i)
  let v : ι → Fin (D+1) → ℝ := fun i c => (z i c : ℝ)
  let S := v '' (J : Set ι)
  let P := Pi.basisFun ℝ (Fin (D+1))
  have h₀ : LinearIndepOn ℝ (id : (Fin (D+1) → ℝ) → _) ∅ :=
    linearIndepOn_empty ℝ id
  let L := h₀.extend (Set.empty_subset S)
  have hLS : L ⊆ S := h₀.extend_subset (Set.empty_subset S)
  have hL : LinearIndepOn ℝ id L := h₀.linearIndepOn_extend (Set.empty_subset S)
  have hspan : S ⊆ Submodule.span ℝ L := h₀.subset_span_extend (Set.empty_subset S)
  have htop : (⊤ : Submodule ℝ (Fin (D+1) → ℝ)) ≤ Submodule.span ℝ (L ∪ Set.range P) :=
    P.span_eq.ge.trans (Submodule.span_mono Set.subset_union_right)
  let B₀ := Module.Basis.extendLe hL Set.subset_union_left htop
  let B := B₀.reindex (P.indexEquiv B₀).symm
  have hLB : L ⊆ Set.range B := by
    rw [Module.Basis.range_reindex]
    exact Module.Basis.subset_extendLe hL Set.subset_union_left htop
  have hB : Set.range B ⊆ L ∪ Set.range P := by
    rw [Module.Basis.range_reindex]
    exact Module.Basis.extendLe_subset hL Set.subset_union_left htop
  have hU1 : (1 : ℤ) ≤ (U : ℤ) := by omega
  have hlift : ∀ r, ∃ row : Fin (D+1) → ℤ,
      (∀ c, (row c : ℝ) = B r c) ∧ (∀ c, |row c| ≤ (U : ℤ)) := by
    intro r
    rcases hB (Set.mem_range_self r) with hr | ⟨j, hj⟩
    · obtain ⟨i, hi, he⟩ := hLS hr
      refine ⟨z i, fun c => congrFun he c, fun c => ?_⟩
      refine Fin.cases (by simpa [z] using hU1) (fun k => ?_) c
      simpa [z] using hp i hi k
    · refine ⟨Pi.single j (1 : ℤ), ?_, ?_⟩
      · intro c
        rw [← hj]
        simp [P, Pi.basisFun_apply, Pi.single_apply]
      · intro c
        by_cases hc : c = j
        · subst c; simpa using hU1
        · simp [Pi.single_eq_of_ne hc]
  choose row he hm using hlift
  let M := Matrix.of row
  have hdet : M.det ≠ 0 := by
    have hrow : (M.map (fun x => (x : ℝ))).row = B := by
      funext i j
      exact he i j
    have hunit := Matrix.linearIndependent_row_iff_isUnit.mp (hrow ▸ B.linearIndependent)
    have hne := (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit).ne_zero
    rwa [← Int.cast_det, Ne, Int.cast_eq_zero] at hne
  -- The original hyperplane annihilates L, so the extension added a row.
  obtain ⟨b₀, γ₀, hb₀, hinc₀⟩ := h
  let u : Fin (D+1) → ℝ := Fin.cons (-γ₀) b₀
  have hx : ∃ r, B r ∉ L := by
    by_contra! hsub
    have hz : dotProductEquiv ℝ (Fin (D+1)) u = 0 := by
      refine B.ext fun r => ?_
      obtain ⟨i, hi, heq⟩ := hLS (hsub r)
      rw [← heq]
      change u ⬝ᵥ v i = 0
      simp [dotProduct, u, v, z, Fin.sum_univ_succ, hinc₀ i hi]
    have hu := (dotProductEquiv ℝ (Fin (D+1))).injective (hz.trans (map_zero _).symm)
    exact hb₀ (funext fun j => by simpa [u] using congrFun hu j.succ)
  obtain ⟨r₀, hr₀⟩ := hx
  let w : Fin (D+1) → ℤ := fun c => M.adjugate c r₀
  have hmul (r : Fin (D+1)) :
      ∑ c, M r c * w c = if r = r₀ then M.det else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, w] using
      congrFun (congrFun (Matrix.mul_adjugate M) r) r₀
  let ψ := dotProductEquiv ℝ (Fin (D+1)) (fun j => (w j : ℝ))
  have hker : L ⊆ (LinearMap.ker ψ : Set (Fin (D+1) → ℝ)) := by
    intro x hx
    obtain ⟨r, rfl⟩ := hLB hx
    have hrr : r ≠ r₀ := fun heq => hr₀ (heq ▸ hx)
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change (fun j => (w j : ℝ)) ⬝ᵥ B r = 0
    rw [dotProduct_comm, dotProduct]
    have h := hmul r
    rw [ite_eq_right hrr] at h
    simp only [← he]
    exact_mod_cast h
  let b := fun j : Fin D => w j.succ
  let γ := -w 0
  have hinc (i) (hi : i ∈ J) : ∑ j, b j * p i j = γ := by
    have hmem : v i ∈ LinearMap.ker ψ :=
      (Submodule.span_le.mpr hker) (hspan ⟨i, hi, rfl⟩)
    rw [LinearMap.mem_ker] at hmem
    change ∑ c, (w c : ℝ) * (z i c : ℝ) = 0 at hmem
    have hs : ∑ c, w c * z i c = 0 := by exact_mod_cast hmem
    simp [Fin.sum_univ_succ, z] at hs
    dsimp [b, γ]
    linarith
  have hb : b ≠ 0 := by
    intro hzero
    obtain ⟨i, hi⟩ := hJ
    have hw : w 0 = 0 := by simpa [hzero, γ] using hinc i hi
    have hall : ∀ c, w c = 0 := Fin.cases hw (fun j => congrFun hzero j)
    exact hdet (by simpa [hall] using (hmul r₀).symm)
  refine ⟨b, γ, hb, ?_, fun j => adjugate_bound M hm j.succ r₀, hinc⟩
  simpa [γ, w] using adjugate_bound M hm 0 r₀

end Lumii.Lens
