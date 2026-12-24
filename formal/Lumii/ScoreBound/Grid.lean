import Lumii.ScoreBound.Model

/-!
On each coordinate axis, the two tails of a largest range meet at
one index. The scale leaves room for independent choices on the other axes.
-/

namespace Lumii.ScoreBound
noncomputable section

abbrev Label (D m : ℕ) := Fin D × Fin m × Bool
abbrev Choice (D m : ℕ) := Fin D → Fin m
abbrev Point (D : ℕ) := EuclideanSpace ℝ (Fin D)

def radius (D m : ℕ) : ℝ := 32 * D * (m : ℝ)^2

variable {D m : ℕ}

def mark (D : ℕ) (k : Fin m) (s : Bool) : ℝ :=
  4 * (k.val : ℝ) + if s then radius D m - 1 else -(radius D m - 1)

def raw (i : Label D m) : Point D :=
  WithLp.toLp 2 (fun j => if j = i.1 then mark D i.2.1 i.2.2 else 0)

def site (i : Label D m) : Point D := (radius D m)⁻¹ • raw i

def node (h : Choice D m) : Point D := WithLp.toLp 2 (fun j => 4 * ((h j).val : ℝ))

def centre (h : Choice D m) : Point D := (radius D m)⁻¹ • node h

def chosen (h : Choice D m) (i : Label D m) : Prop :=
  if i.2.2 then i.2.1 ≤ h i.1 else h i.1 ≤ i.2.1

theorem radius_pos (hD : 0 < D) (hm : 0 < m) : 0 < radius D m := by
  unfold radius
  positivity

theorem radius_large (hD : 0 < D) (hm : 0 < m) : 4 * (m : ℝ) + 1 < radius D m := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hy : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold radius
  nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg (m:ℝ))]

theorem site_test (hD : 0 < D) (hm : 0 < m) (x : Point D) (i : Label D m) :
    dist x (site i) ≤ 1 ↔ ‖radius D m • x - raw i‖ ≤ radius D m := by
  have hr := radius_pos hD hm
  have he : ‖radius D m • (x - site i)‖ = radius D m * ‖x - site i‖ := by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
  rw [dist_eq_norm, ← mul_le_mul_iff_right₀ hr, mul_one, ← he, smul_sub, site,
    smul_inv_smul₀ hr.ne']

@[simp] theorem label_card (D m : ℕ) : Fintype.card (Label D m) = 2*D*m := by
  simp [Label]
  ring

@[simp] theorem choice_card (D m : ℕ) : Fintype.card (Choice D m) = m^D := by
  simp [Choice]

end
end Lumii.ScoreBound
