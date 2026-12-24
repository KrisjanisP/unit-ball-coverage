import Lumii.Localize.NearTight

namespace Lumii.Localize.Nearest

open Lumii.ScoreBound

/-- On the same sites, allowing zero weights forces a growing menu while weights in
`[1, 2]` need only a dimension-dependent menu. For `m ≥ 2` the minimum miss count is one. -/
theorem one_miss (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) :
    ∃ (I : Type) (_ : Fintype I) (p : I → Point (d + 1)),
      Fintype.card I = 2 * d * m + 2 ∧ Function.Injective p ∧
      (∀ i j, ∃ t : ℚ, p i j = (t : ℝ)) ∧
      (∃ x, Fintype.card I ≤ (captured p x).card + 1) ∧
      (2 ≤ m → ∀ x, (captured p x).card < Fintype.card I) ∧
      (∀ F : Finset (Score I), (∀ f ∈ F, Preserves f) →
        Represents (captured p) F (fun w => ∀ i, w i = 0 ∨ w i = 1) → m ^ d ≤ F.card) ∧
      ∃ F : Finset (Score I), F.card ≤ 1 + (d + 2).choose 2 ∧
        (∀ f ∈ F, ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
        Represents (captured p) F (fun w => ∀ i, 1 ≤ w i ∧ w i ≤ 2) := by
  let N := 2 * d * m + 2
  let p : Tilt.Tag d m 0 0 → Point (d + 1) := Tilt.sites N
  let s := (Tilt.R d N)⁻¹ • Tilt.high d N
  have hN : 0 < N := by unfold N; omega
  have hu : m ≤ N :=
    (Nat.le_mul_of_pos_left m (show 0 < 2 * d by omega)).trans (Nat.le_add_right _ _)
  have he : 2 * 0 + 1 ≤ N := hN
  have hcard : Fintype.card (Tilt.Tag d m 0 0) = 2 * d * m + 2 := Tilt.tag_card d m 0 0
  have hs : Fintype.card (Tilt.Tag d m 0 0) ≤ (captured p s).card + 1 :=
    Tilt.seed_count hN hu he
  refine ⟨Tilt.Tag d m 0 0, inferInstance, p, hcard, Tilt.sites_injective hN hu he,
    Tilt.sites_rational N, ⟨s, hs⟩, ?_, ?_, ?_⟩
  · intro hm2 x
    have hK : Tilt.K d m 0 0 + d * (m - 1) = Fintype.card (Tilt.Tag d m 0 0) := by
      rw [hcard, Tilt.K, Nat.mul_add, Nat.mul_one, Nat.mul_assoc 2 d m, Nat.mul_sub, Nat.mul_one]
      have := Nat.le_mul_of_pos_right d hm
      omega
    by_cases h : Tilt.HasNeg (captured p x)
    · have hpos : 0 < d * (m - 1) := Nat.mul_pos hd (by omega)
      exact (Tilt.neg_card hN hm he x h).trans_lt (by omega)
    · have hbound := (Tilt.no_neg hm _ h).2
      rw [Tilt.common_size, hK] at hbound
      exact hbound
  · intro F hf hrep
    simpa using Tilt.grid_bound hN hm hu he (le_refl (0 : ℝ)) zero_lt_one
      (by simp) F hf hrep
  · have hmiss : (misses p (fun _ => 1) s).card ≤ 1 := by
      have hcompl : misses p (fun _ => 1) s = (caught p (fun _ => 1) s)ᶜ := by
        ext i
        simp [misses, caught, not_le]
      rw [hcompl, caught_unit, Finset.card_compl]
      omega
    obtain ⟨F, hsize, hlin, hrep⟩ := bounded_forms p (fun _ => 1) s 1 hmiss 2 (by norm_num)
    refine ⟨F, ?_, hlin, hrep⟩
    have htwo : 2 ≤ Fintype.card (Tilt.Tag d m 0 0) := by omega
    have hchoose : (d + 2).choose d = (d + 2).choose 2 := by
      simpa using Nat.choose_symm (show 2 ≤ d + 2 by omega)
    rwa [finrank_euclideanSpace_fin, Nat.succ_sub_one, Nat.cast_one, mul_one,
      Nat.floor_ofNat, min_eq_right htwo, Nat.one_mul, Nat.add_comm 2 d, hchoose] at hsize

end Lumii.Localize.Nearest
