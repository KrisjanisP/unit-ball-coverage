import Lumii.Localize.Skew
import Lumii.Localize.NearOpt

/-!
Fix the scores before choosing the weights. A closest optimum occurs in
the shallow menu whenever the missed weight bounds the number of misses.
-/

namespace Lumii.Localize.Nearest

open Lumii.ScoreBound

def Represents {I X : Type} (R : X → Finset I) (F : Finset (Score I))
    (W : (I → ℝ) → Prop) : Prop :=
  ∀ w, W w → ∃ x,
    (∀ y, prize (R y) w ≤ prize (R x) w) ∧
    (∀ f ∈ F, f w ≤ prize (R x) w) ∧
    ∃ f ∈ F, f w = prize (R x) w

private theorem prize_linear {ι : Type} (S : Finset ι) :
    ∃ g : (ι → ℝ) →ₗ[ℝ] ℝ, prize S = ⇑g := by
  refine ⟨{ toFun := prize S
            map_add' := ?_
            map_smul' := ?_ }, rfl⟩
  · intro w v
    simp [prize, Finset.sum_add_distrib]
  · intro a w
    simp [prize, Finset.mul_sum]

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

theorem shallow_forms (p : ι → E) (r : ι → ℝ) (s : E) (b : ℕ) :
    ∃ F : Finset (Score ι), F.card ≤ 1 + (misses p r s).card *
      (b + (Module.finrank ℝ E - 1)).choose (Module.finrank ℝ E - 1) ∧
      (∀ f ∈ F, ∃ g : (ι → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
      Represents (caught p r) F (fun w => (∀ i, 0 ≤ w i) ∧
        ∀ x, prize (misses p r x) w ≤ prize (misses p r s) w → (misses p r x).card ≤ b) := by
  classical
  have hfin := shallow_finite p r s b
  refine ⟨hfin.toFinset.image (fun x => prize (caught p r x)), ?_, ?_, ?_⟩
  · apply Finset.card_image_le.trans
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact shallow_card p r s b
  · intro f hf
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
    exact prize_linear _
  · rintro w ⟨hw, hb⟩
    have hm : Monotone (fun B => prize B w) := fun _ _ h =>
      Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => hw i
    obtain ⟨x, hx⟩ := exists_optimal p r s _ hm
    obtain ⟨hmenu, hmiss⟩ := missed_weight p r w s x hw hx
    have hsh : x ∈ shallow p r s b := ⟨hmenu, hb x hmiss⟩
    refine ⟨x, hx.1, ?_, prize (caught p r x),
      Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hsh), rfl⟩
    intro f hf
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hf
    exact hx.1 y

theorem bounded_forms (p : ι → E) (r : ι → ℝ) (s : E)
    (k : ℕ) (hk : (misses p r s).card ≤ k) (L : ℝ) (hL : 1 ≤ L) :
    ∃ F : Finset (Score ι), F.card ≤ 1 + k *
      (min (Fintype.card ι) ⌊L * k⌋₊ + (Module.finrank ℝ E - 1)).choose
        (Module.finrank ℝ E - 1) ∧
      (∀ f ∈ F, ∃ g : (ι → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
      Represents (caught p r) F (fun w => ∀ i, 1 ≤ w i ∧ w i ≤ L) := by
  obtain ⟨F, hc, hlin, hrep⟩ := shallow_forms p r s (min (Fintype.card ι) ⌊L * k⌋₊)
  refine ⟨F, hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _), hlin, ?_⟩
  intro w hw
  apply hrep w
  refine ⟨fun i => zero_le_one.trans (hw i).1, ?_⟩
  intro x hx
  refine le_min (Finset.card_le_univ _) (Nat.le_floor ?_)
  calc
    ((misses p r x).card : ℝ) = ∑ _i ∈ misses p r x, (1 : ℝ) := by simp
    _ ≤ prize (misses p r x) w := Finset.sum_le_sum fun i _ => (hw i).1
    _ ≤ prize (misses p r s) w := hx
    _ ≤ ∑ _i ∈ misses p r s, L := Finset.sum_le_sum fun i _ => (hw i).2
    _ = L * (misses p r s).card := by simp [mul_comm]
    _ ≤ L * k := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (zero_le_one.trans hL)

theorem nonnegative_forms (p : ι → E) (r : ι → ℝ) (s : E)
    (k : ℕ) (hk : (misses p r s).card ≤ k) :
    ∃ F : Finset (Score ι), F.card ≤ 1 + k *
      (Fintype.card ι + (Module.finrank ℝ E - 1)).choose (Module.finrank ℝ E - 1) ∧
      (∀ f ∈ F, ∃ g : (ι → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
      Represents (caught p r) F (fun w => ∀ i, 0 ≤ w i) := by
  obtain ⟨F, hc, hlin, hrep⟩ := shallow_forms p r s (Fintype.card ι)
  refine ⟨F, hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _), hlin, ?_⟩
  exact fun w hw => hrep w ⟨hw, fun _ _ => Finset.card_le_univ _⟩

end Lumii.Localize.Nearest
