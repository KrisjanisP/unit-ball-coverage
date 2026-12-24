import Lumii.ScoreBound.Grid

namespace Lumii.ScoreBound

variable {D m : ℕ}

private theorem raw_apply (i : Label D m) (j : Fin D) :
    raw i j = if j = i.1 then mark D i.2.1 i.2.2 else 0 := rfl

private theorem site_apply (i : Label D m) (j : Fin D) :
    site i j = (radius D m)⁻¹ * (if j = i.1 then mark D i.2.1 i.2.2 else 0) := by
  rw [site, PiLp.smul_apply, smul_eq_mul, raw_apply]

private theorem mark_pos (hD : 0 < D) (hm : 0 < m) (k : Fin m) : 0 < mark D k true := by
  have hr := radius_large hD hm
  have hk : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  have hm₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  simp [mark]
  linarith

private theorem mark_neg (hD : 0 < D) (hm : 0 < m) (k : Fin m) : mark D k false < 0 := by
  have hr := radius_large hD hm
  have hk : (k.val : ℝ) < m := Nat.cast_lt.mpr k.isLt
  simp [mark]
  linarith

private theorem mark_ne_zero (hD : 0 < D) (hm : 0 < m) (k : Fin m) (s : Bool) :
    mark D k s ≠ 0 := by
  cases s
  · exact (mark_neg hD hm k).ne
  · exact (mark_pos hD hm k).ne'

theorem site_injective (hD : 0 < D) (hm : 0 < m) :
    Function.Injective (site (D:=D) (m:=m)) := by
  rintro ⟨d₁, k₁, s₁⟩ ⟨d₂, k₂, s₂⟩ h
  have hr : 0 < radius D m := radius_pos hD hm
  have hraw : raw (d₁, k₁, s₁) = raw (d₂, k₂, s₂) := by
    have h' := congrArg (fun x : Point D => radius D m • x) h
    simpa only [site, smul_inv_smul₀ hr.ne'] using h'
  have hcoord : raw (d₁, k₁, s₁) d₁ = raw (d₂, k₂, s₂) d₁ :=
    congrArg (fun x : Point D => x d₁) hraw
  rw [raw_apply, raw_apply] at hcoord
  dsimp only at hcoord
  rw [ite_eq_left rfl] at hcoord
  have hd : d₁ = d₂ := by
    by_contra hne
    rw [ite_eq_right hne] at hcoord
    exact mark_ne_zero hD hm k₁ s₁ hcoord
  rw [ite_eq_left hd] at hcoord
  have hs : s₁ = s₂ := by
    cases s₁ <;> cases s₂
    · rfl
    · linarith [mark_neg hD hm k₁, mark_pos hD hm k₂]
    · linarith [mark_pos hD hm k₁, mark_neg hD hm k₂]
    · rfl
  have hk : k₁ = k₂ := by
    rw [hs, mark, mark] at hcoord
    have hval : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_inj.mp hval)
  rw [hd, hk, hs]

theorem site_rational (i : Label D m) (j : Fin D) : ∃ q : ℚ, site i j = (q : ℝ) := by
  rcases i with ⟨d, k, s⟩
  let r : ℚ := 32 * (D : ℚ) * (m : ℚ) ^ 2
  have hr : radius D m = (r : ℝ) := by
    simp [r, radius]
  by_cases h : j = d
  · cases s
    · refine ⟨r⁻¹ * (4 * (k.val : ℚ) + -(r - 1)), ?_⟩
      simp [site_apply, h, mark, hr]
    · refine ⟨r⁻¹ * (4 * (k.val : ℚ) + (r - 1)), ?_⟩
      simp [site_apply, h, mark, hr]
  · exact ⟨0, by simp [site_apply, h]⟩

end Lumii.ScoreBound
