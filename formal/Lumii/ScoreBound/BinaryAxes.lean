import Lumii.ScoreBound.Interior
import Lumii.ScoreBound.Endpoint

/-! On binary weights a unit step on one axis loses at most one.
If every maximizing pattern is interior, each axis earns at least two. -/

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

private theorem prize_pattern_sub_axis {D m : ℕ} (w : Label D m → ℝ)
    {b c : Choice D m} (j : Fin D) (heq : ∀ k, k ≠ j → b k = c k) :
    prize (pattern b) w - prize (pattern c) w = axisScore w j (b j) - axisScore w j (c j) := by
  have hrest : (∑ k ∈ Finset.univ.erase j, axisScore w k (b k)) =
      ∑ k ∈ Finset.univ.erase j, axisScore w k (c k) := by
    exact Finset.sum_congr rfl fun k hk => by rw [heq k (Finset.mem_erase.mp hk).1]
  rw [prize_pattern w b, prize_pattern w c,
    ← Finset.sum_erase_add Finset.univ (fun k => axisScore w k (b k)) (Finset.mem_univ j),
    ← Finset.sum_erase_add Finset.univ (fun k => axisScore w k (c k)) (Finset.mem_univ j), hrest]
  ring

theorem adjacent_loss {D m : ℕ} {b c : Choice D m} (h : adjacent b c)
    (w : Label D m → ℝ) (hw : bits w) :
    prize (pattern b) w ≤ prize (pattern c) w + 1 := by
  obtain ⟨j, heq, hstep⟩ := h
  have hdiff := prize_pattern_sub_axis w j heq
  have hupper (i : Label D m) : w i ≤ 1 := by
    rcases hw i with hi | hi <;> simp [hi]
  rcases hstep with hbc | hcb
  · linarith only [hdiff, axis_step w j (b j) (c j) hbc.symm,
      bits_nonneg hw (j, c j, true), hupper (j, b j, false)]
  · linarith only [hdiff, axis_step w j (c j) (b j) hcb.symm,
      bits_nonneg hw (j, c j, false), hupper (j, b j, true)]

private theorem axisScore_binary_nat {D m : ℕ} {w : Label D m → ℝ} (hw : bits w)
    (j : Fin D) (a : Fin m) : ∃ n : ℕ, axisScore w j a = n := by
  let z (k : Fin m) (t : Bool) : ℕ := if w (j, k, t) = 0 then 0 else 1
  have hz (k : Fin m) (t : Bool) : (z k t : ℝ) = w (j, k, t) := by
    rcases hw (j, k, t) with h | h <;> simp [z, h]
  refine ⟨∑ k : Fin m, ((if k ≤ a then z k true else 0) +
    (if a ≤ k then z k false else 0)), ?_⟩
  push_cast
  simp only [axisScore, hz]

theorem inner_value {D m : ℕ} (hm : 0 < m) (w : Label D m → ℝ) (hw : bits w)
    (b : Choice D m)
    (hmax : ∀ c : Choice D m, prize (pattern c) w ≤ prize (pattern b) w)
    (hinner : ∀ c : Choice D m, prize (pattern c) w = prize (pattern b) w → c ∈ interior D m) :
    2 * (D : ℝ) ≤ prize (pattern b) w := by
  have haxis (j : Fin D) : 2 ≤ axisScore w j (b j) := by
    let lo : Fin m := ⟨0, hm⟩
    let hi : Fin m := ⟨m - 1, by omega⟩
    let rep (a : Fin m) : Choice D m := fun k => if k = j then a else b k
    have hrep_eq (a : Fin m) : rep a j = a := by simp [rep]
    have hrep_ne (a : Fin m) (k : Fin D) (hk : k ≠ j) : rep a k = b k := by simp [rep, hk]
    have hgap (a : Fin m) (hout : rep a ∉ interior D m) :
        axisScore w j a + 1 ≤ axisScore w j (b j) := by
      have hlt : prize (pattern (rep a)) w < prize (pattern b) w :=
        lt_of_le_of_ne (hmax (rep a)) fun heq => hout (hinner (rep a) heq)
      have hdiff := prize_pattern_sub_axis w j (hrep_ne a)
      rw [hrep_eq a] at hdiff
      have hlt_axis : axisScore w j a < axisScore w j (b j) := by
        linarith only [hlt, hdiff]
      obtain ⟨na, hna⟩ := axisScore_binary_nat hw j a
      obtain ⟨nb, hnb⟩ := axisScore_binary_nat hw j (b j)
      rw [hna, hnb] at hlt_axis ⊢
      have hn : na < nb := by exact_mod_cast hlt_axis
      exact_mod_cast Nat.succ_le_of_lt hn
    have hlo_out : rep lo ∉ interior D m := by
      intro hmem
      rw [interior, Finset.mem_filter] at hmem
      have h0 := (hmem.2 j).1
      rw [hrep_eq lo] at h0
      dsimp [lo] at h0
      omega
    have hhi_out : rep hi ∉ interior D m := by
      intro hmem
      rw [interior, Finset.mem_filter] at hmem
      have h1 := (hmem.2 j).2
      rw [hrep_eq hi] at h1
      dsimp [hi] at h1
      omega
    have hcover := axis_endpoints (bits_nonneg hw) lo hi
      (fun k => Nat.zero_le k.val) (fun k => by rw [Fin.le_def]; dsimp [hi]; omega) j (b j)
    linarith only [hcover, hgap lo hlo_out, hgap hi hhi_out]
  rw [prize_pattern]
  calc
    2 * (D : ℝ) = ∑ _j : Fin D, (2 : ℝ) := by
      simp [nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j : Fin D, axisScore w j (b j) := Finset.sum_le_sum fun j _ => haxis j

end
end Lumii.ScoreBound
