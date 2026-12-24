import Lumii.Localize.TiltSites

namespace Lumii.Localize.Tilt

open Lumii.ScoreBound
noncomputable section

variable {d m e r N : ℕ}

private theorem spot_sq {a : ℝ} (ha : 4 * (N : ℝ) + 2 < a) {k i : ℕ}
    (hk : k ≤ N) (hi : i ≤ N) (s : Bool) (hs : if s then i ≤ k else k ≤ i) :
    (4 * (k : ℝ) - spot a i s)^2 ≤ (a - 1)^2 := by
  have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
  have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
  cases s
  · have h : (k : ℝ) ≤ i := by exact_mod_cast (show k ≤ i from hs)
    simp only [spot, Bool.false_eq_true, ite_false]
    exact sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
  · have h : (i : ℝ) ≤ k := by exact_mod_cast (show i ≤ k from hs)
    simp only [spot, ite_true]
    exact sq_le_sq' (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) i])

private theorem coord_sq (hm : m ≤ N) (k : Fin m) :
    (4 * (k.val : ℝ))^2 ≤ (4 * (N : ℝ))^2 := by
  have hk : (k.val : ℝ) ≤ N := by exact_mod_cast k.isLt.le.trans hm
  exact sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) k.val]) (by linarith)

private theorem horizontal (hN : 0 < N) (hm : m ≤ N) (he : 2 * e + 1 ≤ N)
    (b : Pick d m e) (j : Fin d) (i : Fin m) (s : Bool) (hs : chosen b.1 (j, i, s)) :
    ‖pickPoint b - point (H d N) (fun u => if u = j then spot (A d N) i.val s else 0)‖^2
      ≤ (R d N)^2 := by
  have hv : ((b.2 0).val : ℝ) ≤ N := by exact_mod_cast (show (b.2 0).val ≤ N by omega)
  have hz : (4 * ((b.2 0).val : ℝ) - H d N)^2 ≤ (H d N)^2 :=
    sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (b.2 0).val])
      (by linarith [scale_H d hN, Nat.cast_nonneg (α := ℝ) N])
  have hsum :
      (∑ u : Fin d, (4 * ((b.1 u).val : ℝ) - if u = j then spot (A d N) i.val s else 0)^2)
        ≤ d * (4 * (N : ℝ))^2 + (A d N - 1)^2 := by
    calc
      _ ≤ ∑ u : Fin d, ((4 * (N : ℝ))^2 + if u = j then (A d N - 1)^2 else 0) := by
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hu : u = j
        · subst u
          rw [ite_eq_left rfl, ite_eq_left rfl]
          refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
          exact spot_sq (scale_A d hN) ((b.1 j).isLt.le.trans hm) (i.isLt.le.trans hm) s hs
        · simp only [ite_eq_right hu, sub_zero, add_zero]
          exact coord_sq hm (b.1 u)
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [norm_point, pickPoint, point_zero, pythagoras]
  simp only [point_succ]
  linarith only [hz, hsum, margin d hN, sq_nonneg (N : ℝ)]

private theorem vertical (hN : 0 < N) (hm : m ≤ N) (b : Pick d m e) (z : ℝ)
    (hz : (4 * ((b.2 0).val : ℝ) - z)^2 ≤ (R d N - 1)^2) :
    ‖pickPoint b - point z (fun _ => 0)‖^2 ≤ (R d N)^2 := by
  have hsum : (∑ u : Fin d, (4 * ((b.1 u).val : ℝ))^2) ≤ d * (4 * (N : ℝ))^2 := by
    calc
      _ ≤ ∑ _u : Fin d, (4 * (N : ℝ))^2 := Finset.sum_le_sum fun u _ => coord_sq hm (b.1 u)
      _ = _ := by simp
  rw [norm_point, pickPoint, point_zero]
  simp only [point_succ, sub_zero]
  linarith only [hz, hsum, margin d hN, scale_gap d hN, Nat.cast_nonneg (α := ℝ) N,
    sq_nonneg (N : ℝ)]

theorem covers_profile (hN : 0 < N) (hm : m ≤ N) (he : 2 * e + 1 ≤ N) (b : Pick d m e) :
    profile r b ⊆ captured (sites N) ((R d N)⁻¹ • pickPoint b) := by
  have hk : (b.2 0).val ≤ N := by omega
  have hR : 4 * (N : ℝ) + 2 < R d N := by linarith [scale_H d hN, scale_R d hN]
  intro t ht
  rw [in_ball hN]
  rcases t with ⟨j, i, s⟩ | (⟨j, i, s⟩ | (i | i))
  · simp only [profile, Finset.inl_mem_disjSum, pattern, Finset.mem_filter] at ht
    exact horizontal hN hm he b j i s ht.2
  · simp only [profile, Finset.inr_mem_disjSum, Finset.inl_mem_disjSum, pattern,
      Finset.mem_filter, Fin.eq_zero j] at ht
    apply vertical hN hm b (spot (R d N) i.val s)
    exact spot_sq hR hk (by omega) s ht.2
  · apply vertical hN hm b (spot (R d N) (e + 1 + i.val) false)
    exact spot_sq hR hk (by omega) false (by simp; omega)
  · apply vertical hN hm b (padVal i)
    obtain ⟨hl, hu⟩ := padVal_range i
    have hk' : ((b.2 0).val : ℝ) ≤ N := by exact_mod_cast hk
    exact sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (b.2 0).val]) (by linarith)

end
end Lumii.Localize.Tilt
