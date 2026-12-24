import Lumii.Localize.TiltLower
import Lumii.Localize.NearAsymptotic

/-! Matching lower and upper bounds for fixed-dimensional near-full score menus. -/

namespace Lumii.Localize.Nearest

open Lumii.ScoreBound

theorem Represents.mono {I X : Type} {R : X → Finset I} {F : Finset (Score I)}
    {V W : (I → ℝ) → Prop} (h : Represents R F W) (hVW : ∀ w, V w → W w) :
    Represents R F V :=
  fun w hw => h w (hVW w hw)

theorem binary_contrast_lower (D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℕ, 0 < C ∧ ∀ N k : ℕ, 0 < N → k ≤ N → ∀ L : ℝ, 1 < L →
      ∃ (I : Type) (_ : Fintype I) (p : I → Point D),
        Fintype.card I = N ∧ Function.Injective p ∧ (∀ i j, ∃ t : ℚ, p i j = (t : ℝ)) ∧
        (∃ x, N ≤ (captured p x).card + k) ∧
        ∀ F : Finset (Score I), (∀ f ∈ F, Preserves f) →
          Represents (captured p) F (fun w => ∀ i, w i = 1 ∨ w i = L) →
          1 + k * (min N ⌊L * k⌋₊) ^ (D - 1) ≤ C * F.card := by
  obtain ⟨C, hC, h⟩ := Tilt.contrast_lower D hD
  refine ⟨C, hC, ?_⟩
  intro N k hN hk L hL
  obtain ⟨I, inst, p, hcard, hinj, hrat, hnear, hlower⟩ :=
    h N k (min N ⌊L * k⌋₊) hN hk (min_le_left _ _)
  have hcut : ((min N ⌊L * k⌋₊ : ℕ) : ℝ) ≤ L * k :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (mul_nonneg (zero_le_one.trans hL.le) (Nat.cast_nonneg k)))
  exact ⟨I, inst, p, hcard, hinj, hrat, hnear,
    hlower 1 L zero_le_one hL (by simpa only [one_mul] using hcut)⟩

theorem cube_lower (D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℕ, 0 < C ∧ ∀ N k : ℕ, 0 < N → k ≤ N →
      ∃ (I : Type) (_ : Fintype I) (p : I → Point D),
        Fintype.card I = N ∧ Function.Injective p ∧ (∀ i j, ∃ t : ℚ, p i j = (t : ℝ)) ∧
        (∃ x, N ≤ (captured p x).card + k) ∧
        ∀ F : Finset (Score I), (∀ f ∈ F, Preserves f) →
          Represents (captured p) F (fun w => ∀ i, w i = 0 ∨ w i = 1) →
          1 + k * N ^ (D - 1) ≤ C * F.card := by
  obtain ⟨C, hC, h⟩ := Tilt.contrast_lower D hD
  refine ⟨C, hC, ?_⟩
  intro N k hN hk
  obtain ⟨I, inst, p, hcard, hinj, hrat, hnear, hlower⟩ := h N k N hN hk le_rfl
  exact ⟨I, inst, p, hcard, hinj, hrat, hnear,
    hlower 0 1 le_rfl zero_lt_one (by simpa only [zero_mul, one_mul] using Nat.cast_nonneg k)⟩

/-- Even the binary subdomain requires the indicated order of growth. One linear menu
of that order represents both the full weight interval and its binary subdomain. -/
theorem near_full_minimum (D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℕ, 0 < C ∧ ∀ N k : ℕ, 0 < N → k ≤ N → ∀ L : ℝ, 1 < L →
      let B := 1 + k * (min N ⌊L * k⌋₊) ^ (D - 1)
      ∃ (I : Type) (_ : Fintype I) (p : I → Point D),
        Fintype.card I = N ∧ Function.Injective p ∧ (∀ i j, ∃ t : ℚ, p i j = (t : ℝ)) ∧
        (∃ x, N ≤ (captured p x).card + k) ∧
        (∀ G : Finset (Score I), (∀ f ∈ G, Preserves f) →
          Represents (captured p) G (fun w => ∀ i, w i = 1 ∨ w i = L) →
          B ≤ C * G.card) ∧
        ∃ F : Finset (Score I), B ≤ C * F.card ∧ F.card ≤ D ^ (D - 1) * B ∧
          (∀ f ∈ F, ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
          Represents (captured p) F (fun w => ∀ i, 1 ≤ w i ∧ w i ≤ L) ∧
          Represents (captured p) F (fun w => ∀ i, w i = 1 ∨ w i = L) := by
  obtain ⟨C, hC, h⟩ := binary_contrast_lower D hD
  refine ⟨C, hC, ?_⟩
  intro N k hN hk L hL
  obtain ⟨I, inst, p, hcard, hinj, hrat, ⟨s, hs⟩, hlower⟩ := h N k hN hk L hL
  obtain ⟨F, hsize, hlin, hrep⟩ :=
    contrast_upper hD p s k (hcard ▸ hk) (hcard ▸ hs) L hL.le
  have hbin : Represents (captured p) F (fun w => ∀ i, w i = 1 ∨ w i = L) :=
    hrep.mono fun w hw i => by
      rcases hw i with hi | hi
      · rw [hi]
        exact ⟨le_rfl, hL.le⟩
      · rw [hi]
        exact ⟨hL.le, le_rfl⟩
  have hpres : ∀ f ∈ F, Preserves f := by
    intro f hf
    obtain ⟨g, rfl⟩ := hlin f hf
    simpa only [add_zero] using affine g 0
  exact ⟨I, inst, p, hcard, hinj, hrat, ⟨s, hs⟩, hlower,
    F, hlower F hpres hbin, hcard ▸ hsize, hlin, hrep, hbin⟩

end Lumii.Localize.Nearest
