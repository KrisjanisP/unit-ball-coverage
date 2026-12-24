import Lumii.Driver.Consensus

/-! Closed box certificates for translation depth and stability of labelled votes.
The certificates need only cover their parent; overlap on a cut is harmless. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus
noncomputable section
open scoped Classical

structure AxisBox where
  lo : Space
  hi : Space
  ordered : ∀ j, lo j ≤ hi j

instance : Membership Space AxisBox where
  mem B y := ∀ j, B.lo j ≤ y j ∧ y j ≤ B.hi j

def AxisBox.gap (B : AxisBox) (x : Space) (j : Fin 3) : ℝ :=
  max 0 (max (B.lo j - x j) (x j - B.hi j))

def AxisBox.distSq (B : AxisBox) (x : Space) : ℝ :=
  ∑ j, B.gap x j ^ 2

theorem AxisBox.distSq_le {B : AxisBox} {y : Space} (hy : y ∈ B) (x : Space) :
    B.distSq x ≤ dist y x ^ 2 := by
  rw [distSq, EuclideanSpace.dist_sq_eq]
  apply Finset.sum_le_sum
  intro j _
  apply pow_le_pow_left₀ (le_max_left 0 _)
  rw [Real.dist_eq]
  refine max_le (abs_nonneg _) (max_le ?_ ?_)
  · exact (sub_le_sub_right (hy j).1 _).trans (le_abs_self _)
  · rw [abs_sub_comm]
    exact (sub_le_sub_left (hy j).2 _).trans (le_abs_self _)

variable {n : ℕ} {v w : Fin n → Space} {r δ : ℝ} {k : ℕ} {B : AxisBox} {y : Space}

/-- Filter labels, not positions: coincident votes count separately. -/
def hits (v : Fin n → Space) (r : ℝ) (y : Space) : Finset (Fin n) :=
  Finset.univ.filter fun i => dist y (v i) ≤ r

def possible (v : Fin n → Space) (r : ℝ) (B : AxisBox) : Finset (Fin n) :=
  Finset.univ.filter fun i => B.distSq (v i) ≤ r ^ 2

theorem hits_subset_possible (hy : y ∈ B) : hits v r y ⊆ possible v r B := by
  intro i hi
  have hd : dist y (v i) ≤ r := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (AxisBox.distSq_le hy (v i)).trans (pow_le_pow_left₀ dist_nonneg hd 2)⟩

inductive BoxCert (v : Fin n → Space) (r : ℝ) (k : ℕ) : AxisBox → Prop where
  | leaf {B : AxisBox} (bound : (possible v r B).card ≤ k) : BoxCert v r k B
  | split {B L R : AxisBox} (cover : ∀ y : Space, y ∈ B → y ∈ L ∨ y ∈ R)
      (left : BoxCert v r k L) (right : BoxCert v r k R) : BoxCert v r k B

theorem BoxCert.bound (cert : BoxCert v r k B) (hy : y ∈ B) : (hits v r y).card ≤ k := by
  induction cert with
  | leaf h => exact (Finset.card_le_card (hits_subset_possible hy)).trans h
  | split cover _ _ ihL ihR => exact (cover y hy).elim ihL ihR

theorem mem_root_of_hit
    (hroot : ∀ i j, B.lo j ≤ v i j - r ∧ v i j + r ≤ B.hi j)
    {i : Fin n} (hi : dist y (v i) ≤ r) : y ∈ B := by
  intro j
  have hd := (PiLp.dist_apply_le y (v i) j).trans hi
  rw [Real.dist_eq, abs_sub_le_iff] at hd
  exact ⟨(hroot i j).1.trans (sub_le_comm.mp hd.2),
    (sub_le_iff_le_add'.mp hd.1).trans (hroot i j).2⟩

theorem hits_empty_outside
    (hroot : ∀ i j, B.lo j ≤ v i j - r ∧ v i j + r ≤ B.hi j)
    (hy : y ∉ B) : hits v r y = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact hy (mem_root_of_hit hroot (i := i) (Finset.mem_filter.mp hi).2)

theorem BoxCert.global_bound (cert : BoxCert v r k B)
    (hroot : ∀ i j, B.lo j ≤ v i j - r ∧ v i j + r ≤ B.hi j)
    (y : Space) : (hits v r y).card ≤ k := by
  by_cases hy : y ∈ B
  · exact cert.bound hy
  · rw [hits_empty_outside hroot hy, Finset.card_empty]
    exact Nat.zero_le _

private theorem hits_perturb (hmove : ∀ i, dist (v i) (w i) ≤ δ) (y : Space) :
    hits v r y ⊆ hits w (r + δ) y := by
  intro i hi
  have hd : dist y (v i) ≤ r := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (dist_triangle y (v i) (w i)).trans (add_le_add hd (hmove i))⟩

/-- The contracted witness and expanded certificate sandwich the optimum for
every perturbation. The triangle inequalities do not need the radius signs. -/
theorem stable_depth (_hδ : 0 ≤ δ) (_hδr : δ ≤ r)
    (hwit : k ≤ (hits v (r - δ) y).card)
    (hroot : ∀ i j, B.lo j ≤ v i j - (r + δ) ∧ v i j + (r + δ) ≤ B.hi j)
    (cert : BoxCert v (r + δ) k B) (hmove : ∀ i, dist (v i) (w i) ≤ δ) :
    (hits w r y).card = k ∧ ∀ z : Space, (hits w r z).card ≤ k := by
  have lower := hits_perturb (r := r - δ) hmove y
  rw [sub_add_cancel] at lower
  have back : ∀ i, dist (w i) (v i) ≤ δ := fun i => (dist_comm _ _).trans_le (hmove i)
  have upper (z : Space) : (hits w r z).card ≤ k :=
    (Finset.card_le_card (hits_perturb back z)).trans (cert.global_bound hroot z)
  exact ⟨le_antisymm (upper y) (hwit.trans (Finset.card_le_card lower)), upper⟩

/-- Agreement at both endpoint thresholds preserves each labelled edge. -/
theorem stable_edges (hδ : 0 ≤ δ)
    (hedges : ∀ i j, i ≠ j →
      (dist (v i) (v j) ≤ 2 * (r - δ) ↔ dist (v i) (v j) ≤ 2 * (r + δ)))
    (hmove : ∀ i, dist (v i) (w i) ≤ δ) (i j : Fin n) (hij : i ≠ j) :
    dist (v i) (v j) ≤ 2 * r ↔ dist (w i) (w j) ≤ 2 * r := by
  have hi := hmove i
  have hj := hmove j
  constructor
  · intro h
    have small := (hedges i j hij).mpr (by linarith only [h, hδ])
    rw [dist_comm] at hi
    linarith only [dist_triangle4 (w i) (v i) (v j) (w j), hi, small, hj]
  · intro h
    rw [dist_comm] at hj
    have large : dist (v i) (v j) ≤ 2 * (r + δ) := by
      linarith only [dist_triangle4 (v i) (w i) (w j) (v j), hi, h, hj]
    linarith only [(hedges i j hij).mpr large, hδ]

end
end Lumii.Driver.Consensus
