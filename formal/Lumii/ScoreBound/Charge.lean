import Mathlib

/-! Count contributions to a finite cover of multiplicity at most two
per score. A shared score contributes one to each of two demands; a
score serving just one demand contributes two to it. -/

namespace Lumii.ScoreBound

open scoped Classical BigOperators

theorem charge {A B : Type} [Fintype A] (F : Finset B) (good : A → B → Prop)
    (I : Finset A) (hcover : ∀ a, ∃ f ∈ F, good a f)
    (hcap : ∀ f ∈ F, (Finset.univ.filter fun a => good a f).card ≤ 2)
    (hunq : ∀ a, a ∉ I → ∀ f ∈ F, good a f →
      (∀ g ∈ F, good a g → g = f) → ∀ b, good b f → b = a) :
    Fintype.card A - I.card / 2 ≤ F.card := by
  let R (f : B) : Finset A := Finset.univ.filter (fun a => good a f)
  let L (a : A) : Finset B := F.filter (good a)
  let v (f : B) : ℕ := if (R f).card ≤ 1 then 2 else 1
  have hv (f : B) : 1 ≤ v f := by
    dsimp [v]
    split <;> omega
  have hf (f : B) (hfF : f ∈ F) : (∑ _a ∈ R f, v f) ≤ 2 := by
    have hc : (R f).card ≤ 2 := hcap f hfF
    rw [Finset.sum_const_nat (fun _ _ => rfl)]
    dsimp [v]
    split <;> omega
  have ha (a : A) : 2 ≤ (∑ f ∈ L a, v f) + (if a ∈ I then 1 else 0) := by
    obtain ⟨f, hfF, haf⟩ := hcover a
    have hfL : f ∈ L a := Finset.mem_filter.mpr ⟨hfF, haf⟩
    have hcard : (L a).card ≤ ∑ g ∈ L a, v g := by
      calc
        (L a).card = ∑ _g ∈ L a, (1 : ℕ) := by simp
        _ ≤ ∑ g ∈ L a, v g := Finset.sum_le_sum (fun g _ => hv g)
    by_cases hI : a ∈ I
    · rw [ite_eq_left hI]
      have hpos : 0 < (L a).card := Finset.card_pos.mpr ⟨f, hfL⟩
      omega
    · rw [ite_eq_right hI, Nat.add_zero]
      by_cases hL : (L a).card ≤ 1
      · have hu (g : B) (hgF : g ∈ F) (hag : good a g) : g = f :=
          Finset.card_le_one.mp hL g (Finset.mem_filter.mpr ⟨hgF, hag⟩) f hfL
        have hR : R f ⊆ {a} := by
          intro b hb
          exact Finset.mem_singleton.mpr (hunq a hI f hfF haf hu b (Finset.mem_filter.mp hb).2)
        have hRcard : (R f).card ≤ 1 := by
          simpa using Finset.card_le_card hR
        have hweight : v f = 2 := ite_eq_left hRcard
        rw [← hweight]
        exact Finset.single_le_sum (fun g _ => Nat.zero_le (v g)) hfL
      · omega
  have hswap : (∑ a, ∑ f ∈ L a, v f) = ∑ f ∈ F, ∑ _a ∈ R f, v f := by
    simp only [L, R, Finset.sum_filter]
    exact Finset.sum_comm
  have hI : (∑ a : A, if a ∈ I then (1 : ℕ) else 0) = I.card := by
    rw [Finset.sum_ite_mem]
    simp
  have hlow : 2 * Fintype.card A ≤ (∑ a, ∑ f ∈ L a, v f) + I.card := by
    calc
      2 * Fintype.card A = ∑ _a : A, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ a : A, ((∑ f ∈ L a, v f) + (if a ∈ I then 1 else 0)) :=
        Finset.sum_le_sum (fun a _ => ha a)
      _ = _ := by rw [Finset.sum_add_distrib, hI]
  have hhigh : (∑ f ∈ F, ∑ _a ∈ R f, v f) ≤ 2 * F.card := by
    calc
      (∑ f ∈ F, ∑ _a ∈ R f, v f) ≤ ∑ _f ∈ F, (2 : ℕ) := Finset.sum_le_sum hf
      _ = _ := by simp [Nat.mul_comm]
  omega

end Lumii.ScoreBound
