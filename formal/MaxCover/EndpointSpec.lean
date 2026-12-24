import Lumii.ScoreBound.CriticalMinima

namespace MaxCover.EndpointSpec
open Lumii.ScoreBound

private theorem critical_two : critical 2 = 7 / 8 := by
  unfold critical
  norm_num

theorem planar_threshold :
    MinimumAt (D := 2) (m := 4) (fun w => ∀ i, 0 ≤ w i) (7 / 8) 16 ∧
    MinimumAt (D := 2) (m := 4) bits (7 / 8) 14 := by
  have h := critical_minima (D := 2) (m := 4) (by omega) (by omega)
  have h2 : (4 : ℕ) ^ 2 - (4 - 2) ^ 2 / 2 = 14 := rfl
  have h1 : (4 : ℕ) ^ 2 = 16 := rfl
  rwa [critical_two, h2, h1] at h

theorem strict_threshold :
    ∀ a : ℝ, 7 / 8 < a → a ≤ 1 → MinimumAt (D := 2) (m := 4) bits a 16 := by
  intro a ha ha1
  have ha' : critical 2 < a := by rwa [critical_two]
  have h := (above_critical (D := 2) (m := 4) (by omega) (by omega) ha' ha1).2
  have h1 : (4 : ℕ) ^ 2 = 16 := rfl
  rwa [h1] at h

theorem small_grid {D m : ℕ} (hd : 0 < D) (hm : 0 < m) (hm' : m ≤ 3) :
    MinimumAt (D := D) (m := m) bits (critical D) (m ^ D) := by
  have hpow : (m - 2) ^ D ≤ 1 := by
    rcases (by omega : m - 2 = 0 ∨ m - 2 = 1) with h0 | h1
    · rw [h0]
      cases D <;> simp
    · rw [h1]
      simp
  have hdiv : (m - 2) ^ D / 2 = 0 := by omega
  have h := (critical_minima hd hm).2
  rwa [hdiv, Nat.sub_zero] at h

end MaxCover.EndpointSpec
