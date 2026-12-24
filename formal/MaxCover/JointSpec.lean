import Lumii.Localize.Joint

/-! Concrete lower bounds under simultaneous depth and subset promises. -/

namespace MaxCover.JointSpec

open Lumii.Localize Lumii.ScoreBound Lumii.WeightScript

private theorem cost_bound {D n : ℕ} {I : Type} [Fintype I] (p : I → Point D)
    (lower : ∀ F : Finset (Score I), (∀ f ∈ F, Preserves f) → Exact (captured p) F →
      n ≤ F.card) (P : Code (Point D) I) (hp : solves p P) : n ≤ P.cost := by
  obtain ⟨F,hcost,hf,he⟩ := script_forms p P hp
  exact (lower F hf he).trans hcost

/-- Two planar grids and one isolated site. Both promises are nontrivial. -/
theorem planar :
    ∃ (I : Type) (_ : Fintype I) (p : I → Point 2),
      Fintype.card I = 25 ∧ Function.Injective p ∧ (∀ i j, ∃ q : ℚ, p i j = (q:ℝ)) ∧
      (∀ x, (captured p x).card ≤ 12) ∧ 12 < Fintype.card I ∧
      count p ≤ 288 ∧ 288 < (Fintype.card I).choose 2 ∧
      (∀ F : Finset (Score I), (∀ f ∈ F, Preserves f) → Exact (captured p) F →
        18 ≤ F.card) ∧
      ∀ P : Code (Point 2) I, solves p P → 18 ≤ P.cost := by
  obtain ⟨I,inst,p,hN,hi,hr,hk,hb,hl⟩ := blocks 2 3 2 1 (by decide) (by decide)
  refine ⟨I,inst,p,hN,hi,hr,hk,?_,hb,?_,hl,cost_bound p hl⟩
  · rw [hN]; decide
  · rw [hN,Nat.choose_two_right]; decide

/-- Four spatial grids and three isolated sites force more scores than sites. -/
theorem spatial :
    ∃ (I : Type) (_ : Fintype I) (p : I → Point 3),
      Fintype.card I = 99 ∧ Function.Injective p ∧ (∀ i j, ∃ q : ℚ, p i j = (q:ℝ)) ∧
      (∀ x, (captured p x).card ≤ 24) ∧ 24 < Fintype.card I ∧
      count p ≤ 55296 ∧ 55296 < (Fintype.card I).choose 3 ∧
      Fintype.card I < 256 ∧
      (∀ F : Finset (Score I), (∀ f ∈ F, Preserves f) → Exact (captured p) F →
        256 ≤ F.card) ∧
      ∀ P : Code (Point 3) I, solves p P → 256 ≤ P.cost := by
  obtain ⟨I,inst,p,hN,hi,hr,hk,hb,hl⟩ := blocks 3 4 4 3 (by decide) (by decide)
  refine ⟨I,inst,p,hN,hi,hr,hk,?_,hb,?_,?_,hl,cost_bound p hl⟩
  · rw [hN]; decide
  · apply (Nat.mul_lt_mul_left (show 0 < Nat.factorial 3 by decide)).mp
    rw [hN,← Nat.descFactorial_eq_factorial_mul_choose]
    decide
  · rw [hN]; decide

/-- The linear term persists even when no set of `D` labels is coverable. -/
theorem zero_budget (D N : ℕ) (hD : 2 ≤ D) :
    ∃ p : Fin N → Point D,
      Function.Injective p ∧ (∀ i j, ∃ q : ℚ, p i j = (q:ℝ)) ∧
      (∀ x, (captured p x).card ≤ 1) ∧ count p = 0 ∧
      (∀ F : Finset (Score (Fin N)), (∀ f ∈ F, Preserves f) → Exact (captured p) F →
        N ≤ F.card) ∧
      ∀ P : Code (Point D) (Fin N), solves p P → N ≤ P.cost := by
  obtain ⟨hi,hr,hk,hb,hl⟩ := isolated_bound D N hD
  exact ⟨pad D,hi,hr,hk,hb,hl,cost_bound _ hl⟩

end MaxCover.JointSpec
