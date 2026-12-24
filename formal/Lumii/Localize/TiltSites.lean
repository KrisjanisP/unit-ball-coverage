import Lumii.Localize.TiltData
import Lumii.Localize.TiltScale

namespace Lumii.Localize.Tilt

open Lumii.ScoreBound
noncomputable section

variable {d m e r N : ℕ}

def point (z : ℝ) (x : Fin d → ℝ) : Point (d + 1) :=
  WithLp.toLp 2 (Fin.cons z x)

@[simp] theorem point_zero (z : ℝ) (x : Fin d → ℝ) : point z x 0 = z := by
  simp [point]

@[simp] theorem point_succ (z : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    point z x j.succ = x j := by
  simp [point]

def spot (a : ℝ) (i : ℕ) (s : Bool) : ℝ :=
  4 * (i : ℝ) + if s then a - 1 else -(a - 1)

def padVal (i : Fin r) : ℝ := (i.val : ℝ) / (r + 1 : ℝ)

def loc (N : ℕ) : Tag d m e r → Point (d + 1)
  | .inl (j, i, s) =>
    point (H d N) (fun u => if u = j then spot (A d N) i.val s else 0)
  | .inr (.inl (_, i, s)) => point (spot (R d N) i.val s) (fun _ => 0)
  | .inr (.inr (.inl i)) => point (spot (R d N) (e + 1 + i.val) false) (fun _ => 0)
  | .inr (.inr (.inr i)) => point (padVal i) (fun _ => 0)

def sites (N : ℕ) (i : Tag d m e r) := (R d N)⁻¹ • loc N i

def pickPoint (b : Pick d m e) : Point (d + 1) :=
  point (4 * ((b.2 0).val : ℝ)) (fun j => 4 * ((b.1 j).val : ℝ))

def high (d N : ℕ) : Point (d + 1) := point (H d N) (fun _ => 0)

theorem radius_pos (d : ℕ) (hN : 0 < N) : 0 < R d N := by
  unfold R
  positivity

theorem padVal_range (i : Fin r) : 0 ≤ padVal i ∧ padVal i < 1 := by
  have hi : (i.val : ℝ) < r := by exact_mod_cast i.isLt
  have hr : 0 < (r + 1 : ℝ) := by positivity
  refine ⟨by unfold padVal; positivity, ?_⟩
  rw [padVal, div_lt_iff₀ hr, one_mul]
  linarith

theorem in_ball (hN : 0 < N) (x : Point (d + 1)) (i : Tag d m e r) :
    i ∈ captured (sites N) ((R d N)⁻¹ • x) ↔ ‖x - loc N i‖ ^ 2 ≤ (R d N)^2 := by
  have hr := radius_pos d hN
  rw [mem_captured, dist_eq_norm, sites, ← smul_sub,
    norm_smul_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one,
    sq_le_sq₀ (norm_nonneg _) hr.le]

theorem norm_point (x : Point (d + 1)) (z : ℝ) (y : Fin d → ℝ) :
    ‖x - point z y‖ ^ 2 = (x 0 - z)^2 + ∑ j : Fin d, (x j.succ - y j)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp only [PiLp.sub_apply, point_zero, point_succ]

end
end Lumii.Localize.Tilt
