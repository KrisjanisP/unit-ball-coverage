import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
The paired sites of the hyperplane encoding. Distances are tested
after rescaling to unit balls; the reach and width estimates use the original
coordinates. All tests are closed, including at the common rim.
-/

open scoped InnerProductSpace

namespace Lumii.Lens

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two sites along a normal, divided by the common ball radius. -/
def endpoint (R : ℝ) (u a : E) (l : ℝ) (s : Bool) : E :=
  R⁻¹ • (u + (if s then l else -l) • a)

section Pair

variable {R l : ℝ} {a u : E}

private theorem endpoint_test (hR : 0 < R) (hu : ⟪a, u⟫_ℝ = 1) (x : E) (s : Bool) :
    dist (R⁻¹ • x) (endpoint R u a l s) ≤ 1 ↔
      ‖x - u‖ ^ 2 - (R ^ 2 - l ^ 2 * ‖a‖ ^ 2) ≤
        if s then 2 * l * (⟪a, x⟫_ℝ - 1) else -(2 * l * (⟪a, x⟫_ℝ - 1)) := by
  rw [endpoint, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR, mul_one,
    ← sq_le_sq₀ (norm_nonneg _) hR.le, sub_add_eq_sub_sub, norm_sub_sq_real,
    real_inner_smul_right, real_inner_comm a, inner_sub_right, hu,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    constructor <;> intro h <;> linarith only [h]

/-- At least one of the two closed balls contains the rescaled centre. -/
theorem near_iff (hR : 0 < R) (hl : 0 < l) (hu : ⟪a, u⟫_ℝ = 1) (x : E) :
    (∃ s : Bool, dist (R⁻¹ • x) (endpoint R u a l s) ≤ 1) ↔
      ‖x - u‖ ^ 2 - 2 * l * |⟪a, x⟫_ℝ - 1| ≤ R ^ 2 - l ^ 2 * ‖a‖ ^ 2 := by
  simp only [Bool.exists_bool, endpoint_test hR hu, Bool.false_eq_true, ite_false, ite_true]
  rw [or_comm, ← le_abs, abs_mul, abs_of_pos (mul_pos two_pos hl), sub_le_comm]

/-- Both closed balls contain the rescaled centre. -/
theorem far_iff (hR : 0 < R) (hl : 0 < l) (hu : ⟪a, u⟫_ℝ = 1) (x : E) :
    (∀ s : Bool, dist (R⁻¹ • x) (endpoint R u a l s) ≤ 1) ↔
      ‖x - u‖ ^ 2 + 2 * l * |⟪a, x⟫_ℝ - 1| ≤ R ^ 2 - l ^ 2 * ‖a‖ ^ 2 := by
  simp only [Bool.forall_bool, endpoint_test hR hu, Bool.false_eq_true, ite_false, ite_true]
  conv_rhs =>
    rw [← le_sub_iff_add_le', ← abs_of_pos (mul_pos two_pos hl), ← abs_mul, abs_le, neg_sub]
  rw [le_neg, neg_sub, and_comm]

end Pair

/-- A common incident point reads off the coefficients of two equal sites.
The offset condition keeps both coefficients nonzero, even for the minus site. -/
theorem endpoint_injective {R : ℝ} {u a : ι → E} {l : ι → ℝ}
    (hR : 0 < R) (ha : Function.Injective a) (hu : ∀ i, ⟪a i, u i⟫_ℝ = 1)
    (hfoot : ∀ i, u i = (‖a i‖ ^ 2)⁻¹ • a i)
    (hl : ∀ i, 0 < l i) (hoff : ∀ i, 1 < l i * ‖a i‖ ^ 2)
    (hcommon : ∀ i j, ∃ x : E, ⟪a i, x⟫_ℝ = 1 ∧ ⟪a j, x⟫_ℝ = 1) :
    Function.Injective (fun t : ι × Bool => endpoint R (u t.1) (a t.1) (l t.1) t.2) := by
  let c (i : ι) (s : Bool) := (‖a i‖ ^ 2)⁻¹ + (if s then l i else -l i)
  have hc (i : ι) (s : Bool) : c i s ≠ 0 := by
    have ha0 : a i ≠ 0 := fun h => by simpa [h] using hu i
    have hn := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha0)
    cases s
    · exact (sub_neg.mpr ((inv_lt_iff_one_lt_mul₀ hn).mpr (hoff i))).ne
    · exact (add_pos (inv_pos.mpr hn) (hl i)).ne'
  rintro ⟨i, s⟩ ⟨j, t⟩ heq
  simp only [endpoint, smul_right_inj (inv_ne_zero hR.ne'), hfoot, ← add_smul] at heq
  change c i s • a i = c j t • a j at heq
  obtain ⟨x, hi, hj⟩ := hcommon i j
  have hcoeff : c i s = c j t := by
    simpa only [real_inner_smul_left, hi, hj, mul_one] using
      congrArg (fun z : E => ⟪z, x⟫_ℝ) heq
  rw [← hcoeff] at heq
  have hij := ha ((smul_right_inj (hc i s)).mp heq)
  subst j
  cases s <;> cases t <;> first
    | rfl
    | simp [c] at hcoeff; linarith only [hcoeff, hl i]

variable [Fintype ι]

/-- Number of covered labels, counting the two sites of each pair separately. -/
def hits (q : ι × Bool → E) (y : E) : ℕ :=
  (Finset.univ.filter fun t => dist y (q t) ≤ 1).card

/-- Indices for which the centre covers at least one site. -/
def coveredPairs (q : ι × Bool → E) (y : E) : Finset ι :=
  Finset.univ.filter fun i => ∃ s, dist y (q (i, s)) ≤ 1

/-- Indices for which the centre covers both sites. -/
def doubles (q : ι × Bool → E) (y : E) : Finset ι :=
  Finset.univ.filter fun i => ∀ s, dist y (q (i, s)) ≤ 1

omit [InnerProductSpace ℝ E] in
/-- A pair contributes once if covered, and once more if doubled. -/
theorem hits_eq (q : ι × Bool → E) (y : E) :
    hits q y = (coveredPairs q y).card + (doubles q y).card := by
  simp only [hits, coveredPairs, doubles, Finset.card_filter, Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  by_cases ht : dist y (q (i, true)) ≤ 1 <;> by_cases hf : dist y (q (i, false)) ≤ 1 <;>
    simp [Bool.exists_bool, Bool.forall_bool, ht, hf]

/-- The reach witness attains the upper bound. Every maximizer recovers
`H` coplanar indices from the doubled pairs and misses no pair. The separate
slab-to-plane argument is used only in `hslab`. -/
theorem scoring [DecidableEq ι] {R ε : ℝ} {a u : ι → E} {l : ι → ℝ}
    {H : ℕ} {OnPlane : Finset ι → Prop} {I : Finset ι}
    (hR : 0 < R) (hl : ∀ i, 0 < l i) (hu : ∀ i, ⟪a i, u i⟫_ℝ = 1)
    (hI : I.card = H) (hmax : ∀ J, OnPlane J → J.card ≤ H)
    (hreach : ∃ x : E, (∀ i ∈ I, ⟪a i, x⟫_ℝ = 1) ∧
      ∀ i, ‖x - u i‖ ^ 2 ≤ R ^ 2 - l i ^ 2 * ‖a i‖ ^ 2)
    (hwidth : ∀ i, (R ^ 2 - l i ^ 2 * ‖a i‖ ^ 2) / (2 * l i) < ε)
    (hslab : ∀ (x : E) (J : Finset ι), (∀ i ∈ J, |⟪a i, x⟫_ℝ - 1| < ε) → OnPlane J) :
    let q := fun t : ι × Bool => endpoint R (u t.1) (a t.1) (l t.1) t.2
    (∃ y, hits q y = Fintype.card ι + H) ∧
    (∀ y, hits q y ≤ Fintype.card ι + H) ∧
    ∀ y, hits q y = Fintype.card ι + H →
      (doubles q y).card = H ∧ OnPlane (doubles q y) ∧
        ∀ i, ∃ s, dist y (q (i, s)) ≤ 1 := by
  intro q
  -- Pull an arbitrary centre back to the original coordinates.
  have hplane (y : E) : OnPlane (doubles q y) := by
    apply hslab (R • y)
    intro i hi
    have hboth := (Finset.mem_filter.mp hi).2
    have hfar := (far_iff hR (hl i) (hu i) (R • y)).mp (by
      rw [inv_smul_smul₀ hR.ne']
      exact hboth)
    refine lt_of_le_of_lt ?_ (hwidth i)
    rw [le_div_iff₀' (mul_pos two_pos (hl i))]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hfar
  have hub (y : E) : hits q y ≤ Fintype.card ι + H := by
    rw [hits_eq]
    exact Nat.add_le_add (Finset.card_le_univ _) (hmax _ (hplane y))
  refine ⟨?_, hub, ?_⟩
  · obtain ⟨x, hx, hr⟩ := hreach
    have hone : coveredPairs q (R⁻¹ • x) = Finset.univ := by
      refine Finset.eq_univ_of_forall fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      apply (near_iff hR (hl i) (hu i) x).mpr
      exact (sub_le_self _ (mul_nonneg (mul_pos two_pos (hl i)).le (abs_nonneg _))).trans (hr i)
    have hboth : I ⊆ doubles q (R⁻¹ • x) := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (far_iff hR (hl i) (hu i) x).mpr ?_⟩
      simpa only [hx i hi, sub_self, abs_zero, mul_zero, add_zero] using hr i
    refine ⟨R⁻¹ • x, le_antisymm (hub _) ?_⟩
    rw [hits_eq, hone, Finset.card_univ, ← hI]
    exact Nat.add_le_add_left (Finset.card_le_card hboth) _
  · intro y hy
    rw [hits_eq] at hy
    have h₁ := Finset.card_le_univ (coveredPairs q y)
    have h₂ := hmax _ (hplane y)
    refine ⟨by omega, hplane y, fun i => ?_⟩
    have hall := Finset.eq_univ_of_card (coveredPairs q y) (by omega)
    have hi : i ∈ coveredPairs q y := hall.symm ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2

end

end Lumii.Lens
