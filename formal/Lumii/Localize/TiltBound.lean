import Lumii.Localize.TiltSites
import Lumii.Localize.TiltCount

namespace Lumii.Localize.Tilt

open Lumii.ScoreBound
noncomputable section

variable {d m e r N : ℕ}

private theorem spot_order {a t : ℝ} {k l : Fin m}
    (hk : |t - spot a k.val true| < a + 1)
    (hl : |t - spot a l.val false| < a + 1) : k ≤ l := by
  by_contra! h
  have hkl : (l.val : ℝ) + 1 ≤ k.val := by
    exact_mod_cast Nat.succ_le_of_lt (show l.val < k.val from h)
  simp [spot] at hk hl
  linarith only [hkl, (abs_lt.mp hk).1, (abs_lt.mp hl).2]

private theorem vertical (hN : 0 < N) (y : Point (d + 1)) (z : ℝ)
    (h : ‖y - point z (fun _ => 0)‖ ^ 2 ≤ (R d N)^2) :
    |y 0 - z| ≤ R d N := by
  rw [norm_point] at h
  have hs : (y 0 - z)^2 ≤ (R d N)^2 :=
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans h
  rwa [sq_le_sq, abs_of_pos (radius_pos d hN)] at hs

private theorem neg_height (hN : 0 < N) (he : 2 * e + 1 ≤ N) (y : Point (d + 1))
    (h : HasNeg (captured (sites (d := d) (m := m) (e := e) (r := r) N)
      ((R d N)⁻¹ • y))) : y 0 ≤ 4 * (N : ℝ) := by
  obtain ⟨i, hi, hz⟩ : ∃ i : ℕ, i < N ∧ |y 0 - spot (R d N) i false| ≤ R d N := by
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [in_ball hN, loc] at hi
      exact ⟨i.val, by omega, vertical hN y _ hi⟩
    · rw [in_ball hN, loc] at hi
      exact ⟨e + 1 + i.val, by omega, vertical hN y _ hi⟩
  have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hi
  simp [spot] at hz
  linarith only [hi', (abs_le.mp hz).2]

private theorem horizontal (hN : 0 < N) (y : Point (d + 1))
    (hy : y 0 ≤ 4 * (N : ℝ)) (j : Fin d) (t : ℝ)
    (h : ‖y - point (H d N) (fun u => if u = j then t else 0)‖ ^ 2 ≤ (R d N)^2) :
    |y j.succ - t| < A d N + 1 := by
  rw [norm_point, pythagoras] at h
  have hs : (y j.succ - t)^2 ≤
      ∑ u : Fin d, (y u.succ - if u = j then t else 0)^2 := by
    simpa using Finset.single_le_sum
      (f := fun u : Fin d => (y u.succ - if u = j then t else 0)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hH : 0 ≤ H d N := by linarith [scale_H d hN, Nat.cast_nonneg (α := ℝ) N]
  have hA : 0 < A d N + 1 := by linarith [scale_A d hN, Nat.cast_nonneg (α := ℝ) N]
  have ht : (y j.succ - t)^2 < (A d N + 1)^2 := by
    linarith only [h, hs, mul_le_mul_of_nonneg_right hy hH, sq_nonneg (y 0), tilt d hN]
  rwa [sq_lt_sq, abs_of_pos hA] at ht

theorem neg_card (hN : 0 < N) (hm : 0 < m) (he : 2 * e + 1 ≤ N) (x : Point (d + 1))
    (h : HasNeg (captured (sites (d := d) (m := m) (e := e) (r := r) N) x)) :
    (captured (sites (d := d) (m := m) (e := e) (r := r) N) x).card ≤ K d m e r := by
  let y := R d N • x
  have hx : x = (R d N)⁻¹ • y := (inv_smul_smul₀ (radius_pos d hN).ne' x).symm
  rw [hx] at h ⊢
  have hy := neg_height hN he y h
  let S := captured (sites (d := d) (m := m) (e := e) (r := r) N) ((R d N)⁻¹ • y)
  have hh (j : Fin d) (i : Fin m) (s : Bool) (hi : Sum.inl (j, i, s) ∈ S) :
      |y j.succ - spot (A d N) i.val s| < A d N + 1 := by
    simp only [S, in_ball hN, loc] at hi
    exact horizontal hN y hy j _ hi
  have hv (i : Fin (e + 1)) (s : Bool) (hi : Sum.inr (Sum.inl (0, i, s)) ∈ S) :
      |y 0 - spot (R d N) i.val s| < R d N + 1 := by
    simp only [S, in_ball hN, loc] at hi
    exact (vertical hN y _ hi).trans_lt (lt_add_one _)
  obtain ⟨b, hb⟩ := subset_profile hm S
    (fun j k l hk hl => spot_order (hh j k true hk) (hh j l false hl))
    (fun k l hk hl => spot_order (hv k true hk) (hv l false hl))
  exact (Finset.card_le_card hb).trans_eq (profile_size r b)

end
end Lumii.Localize.Tilt
