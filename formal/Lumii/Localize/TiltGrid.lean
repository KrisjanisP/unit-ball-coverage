import Lumii.Localize.TiltBound
import Lumii.Localize.TiltCover
import Lumii.Localize.TiltRational
import Lumii.Localize.TiltSeed
import Lumii.Localize.TiltForms
import Lumii.Localize.NearUpper

/-! The grid profiles are captured exactly and force distinct representing scores. -/

namespace Lumii.Localize.Tilt

open Lumii.ScoreBound Lumii.Localize.Nearest
noncomputable section
open scoped Classical

variable {d m e r N : ℕ}

theorem exact_profile (hN : 0 < N) (hm : 0 < m) (hu : m ≤ N) (he : 2 * e + 1 ≤ N)
    (b : Pick d m e) :
    captured (sites (r := r) N) ((R d N)⁻¹ • pickPoint b) = profile r b := by
  have hsub := covers_profile (r := r) hN hu he b
  have hneg : HasNeg (captured (sites (d := d) (m := m) (e := e) (r := r) N)
      ((R d N)⁻¹ • pickPoint b)) :=
    Or.inl ⟨Fin.last e, hsub (common_subset r b (by simp [common]))⟩
  have hcard := neg_card hN hm he _ hneg
  exact (Finset.eq_of_subset_of_card_le hsub (hcard.trans_eq (profile_size r b).symm)).symm

theorem grid_bound (hN : 0 < N) (hm : 0 < m) (hu : m ≤ N) (he : 2 * e + 1 ≤ N)
    {a c : ℝ} (ha : 0 ≤ a) (hac : a < c)
    (hgap : a * ((d * (m - 1) : ℕ) : ℝ) < c * ((e + 1 : ℕ) : ℝ))
    (F : Finset (Score (Tag d m e r))) (hf : ∀ f ∈ F, Preserves f)
    (hrep : Represents (captured (sites N)) F (fun w => ∀ i, w i = a ∨ w i = c)) :
    m ^ d * (e + 1) ≤ F.card := by
  rw [← pick_card]
  refine distinguish (captured (sites N)) (profile r) (common d m e r) (K d m e r)
    (d * (m - 1)) a c ha hac ?_ (profile_injective d m e r) ?_ (profile_size r)
    (common_subset r) ?_ F hf hrep
  · simpa only [common_size] using hgap
  · intro b
    exact ⟨(R d N)⁻¹ • pickPoint b, exact_profile hN hm hu he b⟩
  · intro x
    by_cases h : HasNeg (captured (sites (d := d) (m := m) (e := e) (r := r) N) x)
    · exact Or.inl (neg_card hN hm he x h)
    · exact Or.inr (no_neg hm _ h)

end
end Lumii.Localize.Tilt
