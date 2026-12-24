import Lumii.PlaneCut.Reduce.Half
import Lumii.PlaneCut.Reduce.Merge
import Lumii.PlaneCut.Reduce.Trim
import Lumii.PlaneCut.Reduce.Capacity
import Lumii.PlaneCut.Reduce.Pad
import Lumii.PlaneCut.Parameters

/-!
Deterministic compression for any family with a polynomial mask catalogue.
Only the analytical proof sees the exponential majorant. The algorithm
uses the finite binomial formula at each choice, then restricts the same
query to both sublists at every merge.
-/

namespace Lumii.PlaneCut.Reduce
noncomputable section
open scoped Classical

variable {K : Type*}

def Catalogue.compress [Listing K] (C : Catalogue K) (ρ : ℕ) (F : Finset K) : List K :=
  let H := Nat.clog 2 F.card
  let b := C.mergeExp ρ H
  let S := C.halver.merge b H (pad F)
  C.halver.trim (C.rootExp ρ) (min H b) S

theorem Catalogue.compress_spec [Listing K] (C : Catalogue K) (ρ : ℕ) (hr : 0 < ρ)
    (F : Finset K) (hf : F.Nonempty) :
    let L := C.compress ρ F
    L.Sublist (pad F) ∧ 0 < L.length ∧ L.length ≤ 2 ^ C.rootExp ρ ∧
      ∀ E, C.query E → |freq (pad F) E - freq L E| ≤ 1 / (16 * (ρ : ℝ)) := by
  let H := Nat.clog 2 F.card
  let b := C.mergeExp ρ H
  let S := C.halver.merge b H (pad F)
  obtain ⟨ha, _, hab, _, cost⟩ := C.capacity_spec ρ H hr
  obtain ⟨sub, len, bound⟩ := C.halver.merge_spec b H (ha.trans hab) (pad F) (pad_spec F hf).1
  obtain ⟨sub', len', bound'⟩ := C.halver.trim_spec (C.rootExp ρ) (min H b) ha S len
  refine ⟨sub'.trans sub, len'.symm ▸ (by positivity : 0 < (2 : ℕ)^min (min H b) (C.rootExp ρ)),
    len'.le.trans (Nat.pow_le_pow_right (by decide) (min_le_right _ _)), ?_⟩
  intro E hE
  rw [abs_sub_comm]
  apply (abs_sub_le _ (freq S E) _).trans
  rw [add_comm]
  exact (add_le_add (bound E hE) (bound' E hE)).trans cost

def Catalogue.envelope (C : Catalogue K) := C.A * (1 + C.scale)^C.h

theorem Catalogue.mask_bound (C : Catalogue K) {ρ : ℕ} (hr : 0 < ρ)
    {L : List K} (hl : L.length ≤ 2 ^ C.rootExp ρ) :
    (C.masks L).card ≤ C.envelope * ρ^(4*C.h) := by
  have hlen := hl.trans (C.capacity_spec ρ 0 hr).2.1
  have hp : 1 ≤ ρ^4 := one_le_pow₀ hr
  have hsum : 1 + L.length ≤ (1 + C.scale) * ρ^4 := by rw [add_mul, one_mul]; omega
  refine (C.size L).trans ?_
  rw [envelope, mul_assoc, pow_mul, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum _)

/-- Choose the ratio and the draw budget only from the catalogue constants.
The numerical contraction coefficient is independent of the cost of halving. -/
structure Parameters (C : Catalogue K) where
  ρ : ℕ
  j : ℕ
  ratio : 2 ≤ ρ
  power : 0 < j
  budget : 4 * (C.envelope * ρ^(4*C.h)) < 2 ^ j
  coefficient : let t := 4 * ρ * j
    32 * (1 + (t : ℝ) + (t : ℝ)^2 / (4 * (ρ : ℝ))) ≤ (ρ : ℝ)^2 / 2

theorem Catalogue.parameters (C : Catalogue K) : Nonempty (Parameters C) := by
  obtain ⟨v, j, hr, hj, hb, hc⟩ := Sample.cutting_parameters C.envelope (4*C.h)
  exact ⟨⟨2^v, j, hr, hj, hb, hc⟩⟩

end
end Lumii.PlaneCut.Reduce
