import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Signed floors for the optional three-dimensional proximity filter.
Correctness of the two decisions does not require the anchor neighbourhood.
Only the bound on the integer sum of squares uses a displacement limit.
-/

namespace Lumii.Localize.Nearest

private theorem component_bound {H : Fin 3 → ℤ} {g : ℤ} (hg : 1 ≤ g)
    (hH : ∑ i, H i ^ 2 = g) (i : Fin 3) : |(H i : ℝ)| ≤ g := by
  have hs : H i ^ 2 ≤ g := by
    rw [← hH]
    exact Finset.single_le_sum (f := fun j => H j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have ha : |H i| ≤ g := by
    apply (sq_le_sq₀ (abs_nonneg _) (by omega : 0 ≤ g)).mp
    rw [sq_abs]
    exact hs.trans (by nlinarith)
  exact_mod_cast ha

-- q denotes the exact radical. The perturbation before the two outer
-- floors is H times the signed inner floor error, divided by 2gr.
private theorem floor_error (W g r q J H w : ℝ) (hg : 1 ≤ g) (hr : 1 ≤ r)
    (hH : |H| ≤ g) :
    let t := ⌊W * q⌋
    let a := (W * J + H * t) / (2 * g * r)
    let b := W * w / r
    |(↑(⌊a⌋ - ⌊b⌋) : ℝ) - W / r * ((J + H * q) / (2 * g) - w)| < 5 / 2 := by
  intro t a b
  have hg' : 0 < g := by linarith
  have hr' : 0 < r := by linarith
  have hden : 0 < 2 * g * r := by positivity
  have ht : |(t : ℝ) - W * q| ≤ 1 := by
    unfold t
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (W * q)],
      by linarith [Int.floor_le (W * q)]⟩
  have herr : |a - b - W / r * ((J + H * q) / (2 * g) - w)| ≤ 1 / 2 := by
    have hid : a - b - W / r * ((J + H * q) / (2 * g) - w) =
        H * ((t : ℝ) - W * q) / (2 * g * r) := by
      unfold a b
      field_simp
      ring
    rw [hid, abs_div, abs_mul, abs_of_pos hden, div_le_iff₀ hden]
    exact (mul_le_mul hH ht (abs_nonneg _) hg'.le).trans (by nlinarith)
  rw [Int.cast_sub]
  obtain ⟨hl, hu⟩ := abs_le.mp herr
  apply abs_lt.mpr
  constructor
  · linarith only [hl, Int.lt_floor_add_one a, Int.floor_le b]
  · linarith only [hu, Int.floor_le a, Int.lt_floor_add_one b]

private theorem norm_error (x y : Fin 3 → ℝ) (h : ∀ i, |x i - y i| < 5 / 2) :
    |√(∑ i, x i ^ 2) - √(∑ i, y i ^ 2)| < 5 := by
  let X : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 x
  let Y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 y
  change |√(∑ i, X i ^ 2) - √(∑ i, Y i ^ 2)| < 5
  rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq,
    Real.sqrt_sq (norm_nonneg X), Real.sqrt_sq (norm_nonneg Y)]
  refine lt_of_le_of_lt (abs_norm_sub_norm_le X Y) ?_
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 5)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 3, (5 / 2 : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact sq_le_sq.mpr ((h i).le.trans (le_abs_self _))
    _ < 5 ^ 2 := by norm_num

private theorem thresholds {D W : ℤ} {s : ℝ} (hW : 5 ≤ W)
    (he : |√(D : ℝ) - √s| < 5) :
    (D ≤ (W - 5) ^ 2 → s ≤ (W : ℝ) ^ 2) ∧ ((W + 5) ^ 2 < D → (W : ℝ) ^ 2 < s) := by
  have hw : (5 : ℝ) ≤ W := by exact_mod_cast hW
  obtain ⟨hl, hu⟩ := abs_lt.mp he
  constructor
  · intro h
    have hD : √(D : ℝ) ≤ (W : ℝ) - 5 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by exact_mod_cast h⟩
    exact (Real.sqrt_le_iff.mp (show √s ≤ (W : ℝ) by linarith)).2
  · intro h
    have hD : (W : ℝ) + 5 < √(D : ℝ) :=
      (Real.lt_sqrt (by linarith)).mpr (by exact_mod_cast h)
    exact (Real.lt_sqrt (by linarith)).mp (by linarith)

/-- In units of `r/W`, the signed integer differences approximate the exact
displacement coordinatewise and in length. The lower test certifies a closed
ball hit and the upper test certifies a strict miss. -/
theorem distanceFilter (g r Q : ℤ) (J H w : Fin 3 → ℤ) (hg : 1 ≤ g) (hr : 1 ≤ r)
    (hQ : 0 ≤ Q) (hH : ∑ i, H i ^ 2 = g) :
    let W : ℤ := 2 ^ 24
    let t := ⌊√((W : ℝ) ^ 2 * Q)⌋
    let u := fun i => ⌊((W : ℝ) * J i + (H i : ℝ) * t) / (2 * (g : ℝ) * r)⌋
    let v := fun i => ⌊(W : ℝ) * w i / r⌋
    let d := fun i => (W : ℝ) / r * (((J i : ℝ) + H i * √(Q : ℝ)) / (2 * g) - w i)
    let D := ∑ i, (u i - v i) ^ 2
    (∀ i, |(↑(u i - v i) : ℝ) - d i| < 5 / 2) ∧
      |√(D : ℝ) - √(∑ i, d i ^ 2)| < 5 ∧
      (D ≤ (W - 5) ^ 2 → ∑ i, d i ^ 2 ≤ (W : ℝ) ^ 2) ∧
      ((W + 5) ^ 2 < D → (W : ℝ) ^ 2 < ∑ i, d i ^ 2) := by
  intro W t u v d D
  have hW : 5 ≤ W := by norm_num [W]
  have he : ∀ i, |(↑(u i - v i) : ℝ) - d i| < 5 / 2 := by
    intro i
    unfold u v t d
    rw [Real.sqrt_mul' _ (by exact_mod_cast hQ : (0 : ℝ) ≤ Q),
      Real.sqrt_sq (by exact_mod_cast (show 0 ≤ W by omega) : (0 : ℝ) ≤ W)]
    exact floor_error W g r (√(Q : ℝ)) (J i) (H i) (w i) (by exact_mod_cast hg)
      (by exact_mod_cast hr) (component_bound hg hH i)
  have hn : |√(D : ℝ) - √(∑ i, d i ^ 2)| < 5 := by
    simp only [D, Int.cast_sum, Int.cast_pow]
    exact norm_error (fun i => ↑(u i - v i)) d he
  exact ⟨he, hn, thresholds hW hn⟩

/-- On the anchor neighbourhood, integrality rounds the coordinate allowance
down from `3W + 5/2` to `3W + 2` before squaring. -/
theorem distanceFilter_bound (u v : Fin 3 → ℤ) (d : Fin 3 → ℝ)
    (he : ∀ i, |(↑(u i - v i) : ℝ) - d i| < 5 / 2) :
    let W : ℤ := 2 ^ 24
    (∀ i, |d i| ≤ 3 * (W : ℝ)) →
      (∀ i, |u i - v i| ≤ 3 * W + 2) ∧
      (∑ i, (u i - v i) ^ 2) ≤ 3 * (3 * W + 2) ^ 2 := by
  intro W hd
  have hc : ∀ i, |u i - v i| ≤ 3 * W + 2 := by
    intro i
    have ht := abs_sub_le (↑(u i - v i) : ℝ) (d i) 0
    rw [sub_zero, sub_zero] at ht
    have hi : |(↑(u i - v i) : ℝ)| < 3 * (W : ℝ) + 2 + 1 := by
      linarith only [ht, he i, hd i]
    exact Int.le_of_lt_add_one (by exact_mod_cast hi)
  refine ⟨hc, ?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, (3 * W + 2) ^ 2 :=
      Finset.sum_le_sum fun i _ => sq_le_sq.mpr ((hc i).trans (le_abs_self _))
    _ = _ := by simp

/-- The sum bound and both squared thresholds fit in a signed 64-bit word. -/
theorem distanceFilter_int64 :
    let W : ℤ := 2 ^ 24
    3 * (3 * W + 2) ^ 2 ∈ Set.Ico (0 : ℤ) (2 ^ 63) ∧
      (W - 5) ^ 2 ∈ Set.Ico (0 : ℤ) (2 ^ 63) ∧
      (W + 5) ^ 2 ∈ Set.Ico (0 : ℤ) (2 ^ 63) := by
  norm_num [Set.mem_Ico]

end Lumii.Localize.Nearest
