import Lumii.Driver.Matching
import Lumii.Driver.Ball

/-! A fixed partition of the closed cube into 64 cells of diameter at most two. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus

abbrev Bin := Fin 3 → Fin 4

def binInterval (t : ℝ) : Fin 4 → Prop
  | 0 => -2 ≤ t ∧ t < -1
  | 1 => -1 ≤ t ∧ t < 0
  | 2 => 0 ≤ t ∧ t < 1
  | 3 => 1 ≤ t ∧ t ≤ 2

def memberBin (z : Space) (b : Bin) : Prop :=
  ∀ i, binInterval (z i) (b i)

private theorem interval_cover (t : ℝ) (ht : |t| ≤ 2) : ∃ j, binInterval t j := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  rcases lt_or_ge t (-1) with h | h
  · exact ⟨0, hl, h⟩
  rcases lt_or_ge t 0 with g | g
  · exact ⟨1, h, g⟩
  rcases lt_or_ge t 1 with f | f
  · exact ⟨2, g, f⟩
  exact ⟨3, f, hu⟩

theorem bin_cover (z : Space) (hz : ‖z‖ ≤ 2) : ∃ b, memberBin z b := by
  apply Classical.axiomOfChoice
  intro i
  apply interval_cover
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le z i).trans hz

private theorem interval_unique {t : ℝ} {j k : Fin 4}
    (hj : binInterval t j) (hk : binInterval t k) : j = k := by
  fin_cases j <;> fin_cases k <;> first | rfl | (simp [binInterval] at hj hk; linarith)

theorem bin_unique {z : Space} {b c : Bin} (hb : memberBin z b) (hc : memberBin z c) :
    b = c :=
  funext fun i => interval_unique (hb i) (hc i)

private theorem interval_close {s t : ℝ} {j : Fin 4}
    (hs : binInterval s j) (ht : binInterval t j) : (s - t)^2 ≤ 1 := by
  rw [sq_le_one_iff_abs_le_one, abs_le]
  fin_cases j <;> simp [binInterval] at hs ht <;> constructor <;> linarith

theorem bin_close {z w : Space} {b : Bin} (hz : memberBin z b) (hw : memberBin w b) :
    dist z w ≤ 2 := by
  have h (i : Fin 3) : ((z - w) i)^2 ≤ 1 := interval_close (hz i) (hw i)
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  linarith only [h 0, h 1, h 2]

private theorem interval_test {X A : Type} [Pack A] {a : X → A} {t : X → ℝ}
    (ht : Circuit a t) (j : Fin 4) : Test a (fun x => binInterval (t x) j) := by
  fin_cases j
  · exact ((Circuit.two a).neg.le ht).and (ht.lt (Circuit.one a).neg)
  · exact ((Circuit.one a).neg.le ht).and (ht.lt (Circuit.zero a))
  · exact ((Circuit.zero a).le ht).and (ht.lt (Circuit.one a))
  · exact ((Circuit.one a).le ht).and (ht.le (Circuit.two a))

theorem bin_test {X A : Type} [Pack A] {a : X → A} {z : X → Space}
    (hz : Circuit a z) (b : Bin) : Test a (fun x => memberBin (z x) b) := by
  have h (i : Fin 3) := interval_test (hz.coord i) (b i)
  apply ((h 0).and ((h 1).and (h 2))).congr
  intro x
  simp [memberBin, Fin.forall_fin_succ]

end Lumii.Driver.Consensus
