import Lumii.PlaneCut.Reduce.Bias

/-!
Stream the binomial row using one index, coefficient, sum, and power, with
a natural remaining counter. The meter charges one unit for each real
addition, subtraction, multiplication, division, and comparison. Literals,
casts, natural-number control and meter updates are not charged. This is
an exact-real operation count, not a Lean runtime or bit-complexity bound.
-/

namespace Lumii.PlaneCut.Reduce
noncomputable section
open scoped Classical

private def streamCharge {α : Type} (x : α) : StateM ℕ α := fun ops => (x, ops + 1)

private theorem streamCharge_run (x : ℝ) (ops : ℕ) :
    (streamCharge x).run ops = (x, ops + 1) := rfl

private def streamDivide (x y : ℝ) (_ : 0 < y) : StateM ℕ ℝ :=
  streamCharge (x / y)

private theorem streamDivide_run (x y : ℝ) (h : 0 < y) (ops : ℕ) :
    (streamDivide x y h).run ops = (x / y, ops + 1) := rfl

private theorem streamChooseDenom_pos (i : ℕ) : 0 < (i : ℝ) + 1 := by positivity

/-- Ten operations: three to shift, four multiplications and one comparison
to compute `fail`, then two to weight and accumulate. Each power in `fail`
uses two multiplications: square then multiply by the base or by the square. -/
private def streamAccumulate (l m i : ℕ) (d c acc : ℝ) : StateM ℕ ℝ := do
  let j ← streamCharge (2 * (i : ℝ))
  let shifted ← streamCharge (d + j)
  let x ← streamCharge (shifted - m)
  let l2 ← streamCharge ((l : ℝ) * (l : ℝ))
  let l3 ← streamCharge (l2 * (l : ℝ))
  let x2 ← streamCharge (x * x)
  let x4 ← streamCharge (x2 * x2)
  let f ← streamCharge (if l3 < x4 then 1 else 0)
  let term ← streamCharge (c * f)
  streamCharge (acc + term)

private theorem streamAccumulate_run (l m i : ℕ) (d c acc : ℝ) (ops : ℕ) :
    (streamAccumulate l m i d c acc).run ops =
      (acc + c * fail l (d + 2 * (i : ℝ) - m), ops + 10) := by
  let x := d + 2 * (i : ℝ) - m
  change (acc + c * (if (l : ℝ) * l * l < (x * x) * (x * x) then 1 else 0), ops + 10) =
    (acc + c * fail l x, ops + 10)
  have hl : (l : ℝ) * l * l = (l : ℝ)^3 := by ring
  have hx : (x * x) * (x * x) = x^4 := by ring
  rw [hl, hx, fail]

/-- Four operations to advance the coefficient; the denominator is positive. -/
private def streamAdvance (m i : ℕ) (c : ℝ) : StateM ℕ ℝ := do
  let gap ← streamCharge ((m : ℝ) - i)
  let numerator ← streamCharge (c * gap)
  let denominator ← streamCharge (⟨(i : ℝ) + 1, streamChooseDenom_pos i⟩ : {x : ℝ // 0 < x})
  streamDivide numerator denominator.1 denominator.2

private theorem streamAdvance_run (m i : ℕ) (c : ℝ) (ops : ℕ) :
    (streamAdvance m i c).run ops = (c * ((m : ℝ) - i) / ((i : ℝ) + 1), ops + 4) :=
  rfl

private theorem streamChoose_next (m i : ℕ) (hi : i ≤ m) :
    (m.choose i : ℝ) * ((m : ℝ) - i) / ((i : ℝ) + 1) = (m.choose (i + 1) : ℝ) := by
  apply (div_eq_iff (ne_of_gt (streamChooseDenom_pos i))).2
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq m i)
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi] using h.symm

/-- Arguments after `d` are the remaining count, index, coefficient, sum,
positive power, and meter. Continuation makes a tail call. -/
private def streamLoop (l m : ℕ) (d : ℝ) :
    ℕ → ℕ → ℝ → ℝ → (power : ℝ) → 0 < power → ℕ → ℝ × ℕ
  | 0, i, c, acc, power, hpower, ops =>
    let (acc', ops') := (streamAccumulate l m i d c acc).run ops
    (streamDivide acc' power hpower).run ops'
  | r + 1, i, c, acc, power, hpower, ops =>
    let (acc', ops') := (streamAccumulate l m i d c acc).run ops
    let (c', ops'') := (streamAdvance m i c).run ops'
    let power' := (streamCharge (2 * power)).run ops''
    streamLoop l m d r (i + 1) c' acc' power'.1
      (show 0 < 2 * power from mul_pos (by norm_num) hpower) power'.2

private theorem streamLoop_spec (l m : ℕ) (d : ℝ) (r i : ℕ) (c acc power : ℝ)
    (hpower : 0 < power) (ops : ℕ) (hidx : i + r = m) (hc : c = (m.choose i : ℝ))
    (hacc : acc = ∑ j ∈ Finset.range i, (m.choose j : ℝ) * fail l (d + 2 * (j : ℝ) - m))
    (hpow : power = (2 : ℝ)^i) :
    streamLoop l m d r i c acc power hpower ops = (pascal l m d, ops + (15 * r + 11)) := by
  induction r generalizing i c acc power ops with
  | zero =>
    have h : i = m := by omega
    subst i
    simp only [streamLoop, streamAccumulate_run, streamDivide_run, hc, hacc, hpow,
      pascal, Finset.sum_range_succ, Nat.mul_zero, Nat.zero_add]
  | succ r ih =>
    have hi : i < m := by omega
    have hidx' : i + 1 + r = m := by omega
    have hc' : c * ((m : ℝ) - i) / ((i : ℝ) + 1) = (m.choose (i + 1) : ℝ) := by
      rw [hc, streamChoose_next m i hi.le]
    have hacc' : acc + c * fail l (d + 2 * (i : ℝ) - m) =
        ∑ j ∈ Finset.range (i + 1), (m.choose j : ℝ) * fail l (d + 2 * (j : ℝ) - m) := by
      rw [Finset.sum_range_succ, hc, hacc]
    have hpow' : 2 * power = (2 : ℝ)^(i + 1) := by rw [hpow, pow_succ, mul_comm]
    simp only [streamLoop, streamAccumulate_run, streamAdvance_run, streamCharge_run]
    rw [ih _ _ _ _ _ _ hidx' hc' hacc' hpow']
    congr 1
    omega

/-- The value and exact real-operation count from the same streamed loop. -/
def streamedCounted (l m : ℕ) (d : ℝ) : ℝ × ℕ :=
  streamLoop l m d m 0 1 0 1 (by norm_num) 0

/-- The streamed value, without its operation count. -/
def streamed (l m : ℕ) (d : ℝ) : ℝ := (streamedCounted l m d).1

theorem streamedCounted_spec (l m : ℕ) (d : ℝ) :
    streamedCounted l m d = (pascal l m d, 15 * m + 11) := by
  simpa only [streamedCounted, Nat.zero_add] using
    streamLoop_spec l m d m 0 1 0 1 (by norm_num) 0 (Nat.zero_add m)
      (by simp) (by simp) (by simp)

theorem streamed_eq_pascal (l m : ℕ) (d : ℝ) : streamed l m d = pascal l m d := by
  rw [streamed, streamedCounted_spec]

theorem streamed_charge_le (l m : ℕ) (d : ℝ) :
    (streamedCounted l m d).2 ≤ 15 * (m + 1) := by
  rw [streamedCounted_spec]
  omega

end
end Lumii.PlaneCut.Reduce
