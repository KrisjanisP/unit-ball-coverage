import Lumii.ScoreBound.Factor

/-!
On the grid, a formula computes the optimal prize without sharing any
subtrees. The centre witnessing optimality is not an output of the formula.
-/

namespace Lumii.ScoreBound
noncomputable section

/-- Leaves are free. Every binary gate costs one, including a maximum. -/
inductive Formula (I : Type) where
  | zero
  | var (i : I)
  | add (a b : Formula I)
  | sub (a b : Formula I)
  | maximum (a b : Formula I)

namespace Formula

variable {I : Type} {D m : ℕ}

def cost : Formula I → ℕ
  | .zero | .var _ => 0
  | .add a b | .sub a b | .maximum a b => a.cost + b.cost + 1

def eval (w : I → ℝ) : Formula I → ℝ
  | .zero => 0
  | .var i => w i
  | .add a b => a.eval w + b.eval w
  | .sub a b => a.eval w - b.eval w
  | .maximum a b => max (a.eval w) (b.eval w)

/-- Include the addition to the initial zero, even for a singleton. -/
def sumFin : (n : ℕ) → (Fin n → Formula I) → Formula I
  | 0, _ => .zero
  | n + 1, f => .add (f 0) (sumFin n (fun i => f i.succ))

theorem eval_sumFin (w : I → ℝ) (n : ℕ) (f : Fin n → Formula I) :
    (sumFin n f).eval w = ∑ i, (f i).eval w := by
  induction n with
  | zero => simp [sumFin, eval]
  | succ n ih => rw [sumFin, eval, Fin.sum_univ_succ, ih]

theorem cost_sumFin (n k : ℕ) (f : Fin n → Formula I) (h : ∀ i, (f i).cost + 1 = k) :
    (sumFin n f).cost = n * k := by
  induction n with
  | zero => simp [sumFin, cost]
  | succ n ih =>
    rw [sumFin, cost, ih _ (fun i => h i.succ), Nat.succ_mul]
    have := h 0
    omega

/-- The best gain from staying at `b` or taking up to `r` more steps.
The recursive formula occurs just once in the new tree. -/
def correction (j : Fin D) : (r : ℕ) → (b : Fin m) → b.val + r + 1 = m → Formula (Label D m)
  | 0, _, _ => .zero
  | r + 1, b, h =>
    let c : Fin m := ⟨b.val + 1, by omega⟩
    .maximum .zero (.add (.sub (.var (j, c, true)) (.var (j, b, false)))
      (correction j r c (by dsimp [c]; omega)))

theorem cost_correction (j : Fin D) (r : ℕ) (b : Fin m) (h : b.val + r + 1 = m) :
    (correction j r b h).cost = 3 * r := by
  induction r generalizing b with
  | zero => simp [correction, cost]
  | succ r ih =>
    simp only [correction, cost, ih]
    omega

theorem correction_spec (w : Label D m → ℝ) (j : Fin D) (r : ℕ) (b : Fin m)
    (h : b.val + r + 1 = m) :
    ∃ t : Fin m, b ≤ t ∧
      axisScore w j b + (correction j r b h).eval w = axisScore w j t ∧
      ∀ k : Fin m, b ≤ k → axisScore w j k ≤ axisScore w j t := by
  induction r generalizing b with
  | zero =>
    refine ⟨b, le_rfl, by simp [correction, eval], fun k hk => ?_⟩
    have : k = b := by omega
    exact this ▸ le_rfl
  | succ r ih =>
    let c : Fin m := ⟨b.val + 1, by omega⟩
    have hc : c.val = b.val + 1 := rfl
    have hr : c.val + r + 1 = m := by omega
    obtain ⟨t, ht, he, hu⟩ := ih c hr
    have step : axisScore w j b + (correction j (r + 1) b h).eval w =
        max (axisScore w j b) (axisScore w j t) := by
      change axisScore w j b + max 0
        (w (j, c, true) - w (j, b, false) + (correction j r c hr).eval w) = _
      rw [← max_add_add_left, add_zero, ← he, axis_step w j b c hc]
      congr 1
      ring
    have upper (k : Fin m) (hk : b ≤ k) :
        axisScore w j k ≤ max (axisScore w j b) (axisScore w j t) := by
      rcases hk.eq_or_lt with rfl | hlt
      · exact le_max_left _ _
      · exact (hu k (by omega)).trans (le_max_right _ _)
    rcases le_total (axisScore w j t) (axisScore w j b) with htb | hbt
    · rw [max_eq_left htb] at step upper
      exact ⟨b, le_rfl, step, upper⟩
    · rw [max_eq_right hbt] at step upper
      exact ⟨t, by omega, step, upper⟩

def axis (hm : 0 < m) (j : Fin D) : Formula (Label D m) :=
  let b : Fin m := ⟨0, hm⟩
  .add (.add (.var (j, b, true)) (sumFin m fun k => .var (j, k, false)))
    (correction j (m - 1) b (by dsimp [b]; omega))

theorem cost_axis (hm : 0 < m) (j : Fin D) : (axis hm j).cost + 1 = 4 * m := by
  simp only [axis, cost, cost_correction]
  rw [cost_sumFin m 1 _ (fun _ => rfl)]
  omega

theorem eval_axis (hm : 0 < m) (w : Label D m → ℝ) (j : Fin D) (a : Fin m)
    (ha : ∀ k, axisScore w j k ≤ axisScore w j a) :
    (axis hm j).eval w = axisScore w j a := by
  let b : Fin m := ⟨0, hm⟩
  have hb (k : Fin m) : b ≤ k := Nat.zero_le _
  have base : axisScore w j b = w (j, b, true) + ∑ k : Fin m, w (j, k, false) := by
    have hle (k : Fin m) : k ≤ b ↔ k = b := ⟨fun h => le_antisymm h (hb k), fun e => e.le⟩
    simp [axisScore, Finset.sum_add_distrib, hle, hb]
  obtain ⟨t, _, he, hu⟩ := correction_spec w j (m - 1) b (by dsimp [b]; omega)
  rw [base] at he
  simp only [axis, eval, eval_sumFin]
  exact he.trans (le_antisymm (ha t) (hu a (hb a)))

end Formula

/-- One tree for all nonnegative weights. Only its scalar output is charged;
the optimal centre is a witness to the value, not a computed output. -/
theorem linear_formula {D m : ℕ} (hD : 0 < D) (hm : 0 < m) :
    ∃ F : Formula (Label D m), F.cost ≤ 4 * D * m ∧
      ∀ w : Label D m → ℝ, (∀ i, 0 ≤ w i) → ∃ x : Point D,
        F.eval w = prize (captured site x) w ∧
        ∀ y : Point D, prize (captured site y) w ≤ prize (captured site x) w := by
  refine ⟨Formula.sumFin D (Formula.axis hm), ?_, fun w hw => ?_⟩
  · rw [Formula.cost_sumFin D (4 * m) _ (Formula.cost_axis hm)]
    exact le_of_eq (by ring)
  · obtain ⟨h, hbest⟩ := exists_best hm w
    obtain ⟨he, hu⟩ := factor hD hm w hw h hbest
    refine ⟨centre h, ?_, hu⟩
    rw [Formula.eval_sumFin, he]
    exact Finset.sum_congr rfl fun j _ => Formula.eval_axis hm w j (h j) (hbest j)

end
end Lumii.ScoreBound
