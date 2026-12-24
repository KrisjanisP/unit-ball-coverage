import Lumii.Reduction.Placement
import Lumii.Reduction.Compiler

/-!
The geometry fixes the search before the weights are supplied. The bound
counts the compiled weight operations. Geometry is accounted for separately.
-/

open Lumii.WeightScript

namespace Lumii.Reduction

variable {ι : Type} [Fintype ι]

/- With `n = card ι + 1`, the initial search, all entry scans together,
and the header each cost at most `n^2`. -/
private theorem loop_charge {X A : Type} (c k : ℕ) (first : Search ι X)
    (L : List A) (body : A → Search ι X)
    (hf : first.charge ≤ (Fintype.card ι + 1)^2)
    (hL : L.length ≤ Fintype.card ι + 1)
    (hb : ∀ i, (body i).charge ≤ c * (Fintype.card ι + 1)^(k+1)) :
    (Search.loop first L body).charge ≤ (c+3) * (Fintype.card ι + 1)^(k+2) := by
  let n := Fintype.card ι + 1
  have hs := List.sum_le_length_nsmul (L.map fun i => (body i).charge + n)
    (c * n^(k+1) + n) (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.add_le_add_right (hb i) n)
  rw [List.length_map, smul_eq_mul] at hs
  have hpow : n^2 ≤ n^(k+2) := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  rw [Search.charge]
  calc
    _ ≤ n^2 + n * (c * n^(k+1) + n) + n^2 :=
      Nat.add_le_add (Nat.add_le_add hf (hs.trans (Nat.mul_le_mul_right _ hL)))
        (Nat.le_self_pow (by decide) n)
    _ = c * n^(k+2) + 3 * n^2 := by ring
    _ ≤ c * n^(k+2) + 3 * n^(k+2) := by gcongr
    _ = (c+3) * n^(k+2) := (add_mul _ _ _).symm

theorem sphere_charge (L : List ι) (hL : L.length ≤ Fintype.card ι) (d : ℕ)
    (a : ι → Vec (d+3)) (b : ι → ℝ) :
    (sphere L d a b).charge ≤ (4+3*d) * (Fintype.card ι + 1)^(d+2) := by
  induction d generalizing b with
  | zero =>
    rw [sphere, capBase, Search.charge_map, framed]
    apply loop_charge 1 0
    · exact le_rfl
    · simpa only [List.length_cons, List.length_map] using Nat.succ_le_succ hL
    · intro i
      simp [Search.charge]
  | succ d ih =>
    rw [sphere]
    apply loop_charge (4+3*d) (d+1)
    · rw [capProbe, Search.charge]
      exact Nat.le_self_pow (by decide) _
    · exact hL.trans (Nat.le_succ _)
    · intro i
      split
      · rw [Search.charge_map]
        exact ih _ _
      · rw [capProbe, Search.charge]
        exact (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem place_charge (L : List ι) (hL : L.length ≤ Fintype.card ι) (d : ℕ)
    (p : ι → Vec (d+2)) (r : ι → ℝ) (s : ι → Bool) :
    (place L d p r s).charge ≤ (4+3*d) * (Fintype.card ι + 1)^(d+2) := by
  cases d with
  | zero =>
    rw [place, planeBase]
    apply loop_charge 1 0
    · exact le_rfl
    · exact (List.length_filter_le _ L).trans (hL.trans (Nat.le_succ _))
    · intro i
      simp [Search.charge]
  | succ d =>
    rw [place]
    apply loop_charge (4+3*d) (d+1)
    · rw [Search.charge]
      exact Nat.le_self_pow (by decide) _
    · exact hL.trans (Nat.le_succ _)
    · intro i
      rw [Search.charge_map]
      exact sphere_charge L hL d _ _

theorem balls_nonneg {E : Type} [MetricSpace E] (p : ι → E) (r : ι → ℝ)
    (s : ι → Bool) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : E) :
    0 ≤ balls p r s w x := by
  classical
  unfold balls
  exact Finset.sum_nonneg fun i _ => ite_nonneg (hw i) le_rfl

theorem placement_schedule (L : List ι) (hL : L.length ≤ Fintype.card ι)
    (hAll : ∀ i, i ∈ L) (d : ℕ) (p : ι → Vec (d+2)) (r : ι → ℝ)
    (s : ι → Bool) (hr : ∀ i, 0 ≤ r i) :
    let P := place L d p r s
    (P.compile.cost : ℝ) ≤
      (planFactor+8) * ((4+3*d : ℕ) : ℝ) * ((Fintype.card ι : ℝ)+1)^(d+2) ∧
    ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → P.compile.run w 0 (0,-1) = P.run w := by
  intro P
  constructor
  · refine P.compile_cost.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith [planFactor_nonneg])
    exact_mod_cast place_charge L hL d p r s
  · intro w hw
    apply P.compile_exact w hw 0
    exact (balls_nonneg p r s hw _).trans (place_spec L hAll d p r s w hr hw).1.symm.le

end Lumii.Reduction
