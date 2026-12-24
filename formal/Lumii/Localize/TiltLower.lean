import Lumii.Localize.TiltGrid
import Lumii.Localize.TiltSize

namespace Lumii.Localize.Tilt

open Lumii.ScoreBound Lumii.Localize.Nearest

private theorem cluster (d N : ℕ) :
    ∃ p : Fin N → Point (d + 1), Function.Injective p ∧
      (∀ i j, ∃ t : ℚ, p i j = (t : ℝ)) ∧ captured p 0 = Finset.univ := by
  let p : Fin N → Point (d + 1) := fun i => point (padVal i) (fun _ => 0)
  refine ⟨p, ?_, ?_, Finset.eq_univ_of_forall ?_⟩
  · intro i j h
    have hij := congrArg (fun x : Point (d + 1) => x 0) h
    simp only [p, point_zero, padVal] at hij
    apply Fin.ext
    exact_mod_cast (div_left_inj' (show (N + 1 : ℝ) ≠ 0 by positivity)).mp hij
  · intro i j
    cases j using Fin.cases
    · exact ⟨(i.val : ℚ) / (N + 1 : ℚ), by simp [p, padVal]⟩
    · exact ⟨0, by simp [p]⟩
  · intro i
    obtain ⟨hlo, hhi⟩ := padVal_range i
    rw [mem_captured, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) zero_le_one]
    simp only [p, norm_point]
    simpa using (sq_le_sq₀ hlo zero_le_one).mpr hhi.le

/-- The same rational sites work for every admissible pair of weights. -/
theorem contrast_lower (D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℕ, 0 < C ∧ ∀ N k L : ℕ, 0 < N → k ≤ N → L ≤ N →
      ∃ (I : Type) (_ : Fintype I) (p : I → Point D),
        Fintype.card I = N ∧ Function.Injective p ∧ (∀ i j, ∃ t : ℚ, p i j = (t : ℝ)) ∧
        (∃ x, N ≤ (captured p x).card + k) ∧
        ∀ a c : ℝ, 0 ≤ a → a < c → a * (L : ℝ) ≤ c * (k : ℝ) →
          ∀ F : Finset (Score I), (∀ f ∈ F, Preserves f) →
            Represents (captured p) F (fun w => ∀ i, w i = a ∨ w i = c) →
            1 + k * L ^ (D - 1) ≤ C * F.card := by
  obtain _ | d := D
  · omega
  refine ⟨1 + (8 * (d + 1)) ^ (d + 1) + 16 * (8 * (d + 1)) ^ d, by positivity, ?_⟩
  intro N k L hN hk hL
  rw [Nat.succ_sub_one]
  by_cases h : 8 * (d + 1) ≤ N ∧ 0 < k
  · obtain ⟨m, e, r, hm, hu, he, hfit, hgap, hpow⟩ := grid_size h.1 h.2 hk hL
    have hen := he.trans hk
    have hcard := (tag_card d m e r).trans hfit
    refine ⟨Tag d m e r, inferInstance, sites N, hcard, sites_injective hN hu hen,
      sites_rational N, ⟨(R d N)⁻¹ • high d N, ?_⟩, ?_⟩
    · exact hcard.ge.trans ((seed_count hN hu hen).trans (Nat.add_le_add_left he _))
    · intro a c ha hac hw F hf hrep
      have hgrid := grid_bound hN hm hu hen ha hac (hgap a c ha hac hw) F hf hrep
      exact hpow.trans (Nat.mul_le_mul (Nat.le_add_left _ _) hgrid)
  · obtain ⟨p, hi, hr, hall⟩ := cluster d N
    refine ⟨Fin N, inferInstance, p, Fintype.card_fin _, hi, hr, ⟨0, by simp [hall]⟩, ?_⟩
    intro a c _ _ _ F _ hrep
    obtain ⟨_, _, _, f, hf, _⟩ := hrep (fun _ => a) (fun _ => Or.inl rfl)
    have hpos : 0 < F.card := Finset.card_pos.mpr ⟨f, hf⟩
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ hpos)
    refine le_trans ?_ (Nat.le_add_right _ _)
    apply Nat.add_le_add_left
    by_cases hz : k = 0
    · simp [hz]
    have hn : N ≤ 8 * (d + 1) := by omega
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul (hk.trans hn) (Nat.pow_le_pow_left (hL.trans hn) d)

end Lumii.Localize.Tilt
