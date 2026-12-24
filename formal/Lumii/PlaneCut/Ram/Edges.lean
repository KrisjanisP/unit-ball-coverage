import Lumii.PlaneCut.Ram.Scalar

/-! Fixed-width scalar programs for both wall candidates and the branch filter. -/

open Lumii.SphereChart

namespace Lumii.PlaneCut.Ram.Edge
noncomputable section

private def radicand {n : ℕ} (x a r : Expr n) : Expr n :=
  r.sub (x.sub a).sq

private theorem radicand_val {n : ℕ} (x a r : Expr n) (v : Fin n → ℝ) :
    (radicand x a r).val v = r.val v - (x.val v - a.val v) ^ 2 := by
  simp only [radicand, Expr.sq, Expr.val, pow_two]

private def equal {n : ℕ} (a b : Expr n) : Expr n :=
  (a.weak b).both (b.weak a)

private theorem yes_equal {n : ℕ} (a b : Expr n) (v : Fin n → ℝ) :
    (equal a b).yes v ↔ a.val v = b.val v := by
  simp only [equal, Expr.yes_both, Expr.yes_weak]
  exact le_antisymm_iff.symm

private def test {n : ℕ} (e : Expr n) (v : Fin n → ℝ) : Bool :=
  decide (1 ≤ e.compute v)

private theorem test_spec {n : ℕ} (e : Expr n) (v : Fin n → ℝ)
    {p : Prop} [Decidable p] (h : e.yes v ↔ p) : test e v = decide p := by
  rw [test, Expr.compute_eq]
  by_cases hp : p
  · have he : 1 ≤ e.val v := h.mpr hp
    simp [he, hp]
  · have he : ¬ 1 ≤ e.val v := fun he => hp (h.mp he)
    simp [he, hp]

def wallInput (x lo hi : ℝ) (k : Key) : Fin 6 → ℝ :=
  ![x, lo, hi, k.1 0, k.1 1, k.2]

/-- The upper candidate is emitted first, as in `Direct.wall`. -/
def wallRoot (u : Bool) : Expr 6 :=
  let d : Expr 6 := radicand (.load 0) (.load 3) (.load 5)
  if u then .add (.load 4) (.root d) else .sub (.load 4) (.root d)

def wallTest (u : Bool) : Expr 6 :=
  let y := wallRoot u
  let d : Expr 6 := radicand (.load 0) (.load 3) (.load 5)
  (Expr.weak .zero d).both
    ((Expr.strict (.load 1) y).both
      ((Expr.strict y (.load 2)).both (equal (.dist (.load 0) y (.load 3) (.load 4)) (.load 5))))

def wall (x lo hi : ℝ) (k : Key) : List ℝ :=
  let v := wallInput x lo hi k
  let keep := fun u => if test (wallTest u) v then [(wallRoot u).compute v] else []
  (keep true ++ keep false).dedup

private theorem wallRoot_eq (u : Bool) (x lo hi : ℝ) (k : Key) :
    (wallRoot u).compute (wallInput x lo hi k) =
      if u then k.1 1 + Real.sqrt (k.2 - (x - k.1 0) ^ 2)
      else k.1 1 - Real.sqrt (k.2 - (x - k.1 0) ^ 2) := by
  cases u <;>
    simp only [wallRoot, Bool.false_eq_true, ite_false, ite_true, Expr.compute_eq,
      Expr.val, radicand_val] <;> rfl

private theorem wallTest_eq (u : Bool) (x lo hi : ℝ) (k : Key) :
    let t := (wallRoot u).compute (wallInput x lo hi k)
    test (wallTest u) (wallInput x lo hi k) =
      decide (0 ≤ k.2 - (x - k.1 0) ^ 2 ∧
        lo < t ∧ t < hi ∧ (x - k.1 0) ^ 2 + (t - k.1 1) ^ 2 = k.2) := by
  dsimp only
  apply test_spec
  simp only [wallTest, Expr.yes_both, Expr.yes_weak, Expr.yes_strict,
    yes_equal, Expr.val_dist, Expr.compute_eq, radicand_val, Expr.val]
  rfl

theorem wall_eq (x lo hi : ℝ) (k : Key) : wall x lo hi k = Direct.wall x lo hi k := by
  by_cases h : k.2 - (x - k.1 0) ^ 2 < 0
  · simp [wall, Direct.wall, wallTest_eq, h, not_le.mpr h]
  · let t := k.1 1 + Real.sqrt (k.2 - (x - k.1 0) ^ 2)
    by_cases ht : lo < t ∧ t < hi ∧ (x - k.1 0) ^ 2 + (t - k.1 1) ^ 2 = k.2 <;>
      simp [wall, Direct.wall, wallTest_eq, wallRoot_eq, h, le_of_not_gt h, List.filter_cons,
        ← show t = k.1 1 + Real.sqrt (k.2 - (x - k.1 0) ^ 2) from rfl, ht]

private def arcValue {n : ℕ} (x a b r tag : Expr n) : Expr n :=
  b.add ((Expr.le .one tag .one (.sub .zero .one)).mul (.root (radicand x a r)))

private theorem arcValue_val {n : ℕ} (x a b r tag : Expr n) (v : Fin n → ℝ) :
    (arcValue x a b r tag).val v =
      b.val v + (if 1 ≤ tag.val v then 1 else -1) *
        Real.sqrt (r.val v - (x.val v - a.val v) ^ 2) := by
  simp [arcValue, Expr.val, radicand_val]

def ordinateInput (s : Key) (u : Bool) (x : ℝ) : Fin 5 → ℝ :=
  ![x, s.1 0, s.1 1, s.2, if u then 1 else 0]

def ordinateExpr : Expr 5 := arcValue (.load 0) (.load 1) (.load 2) (.load 3) (.load 4)

def ordinate (s : Key) (u : Bool) (x : ℝ) : ℝ :=
  ordinateExpr.compute (ordinateInput s u x)

theorem ordinate_eq (s : Key) (u : Bool) (x : ℝ) :
    ordinate s u x = Direct.arcOrdinate s u x := by
  rw [ordinate, ordinateExpr, Expr.compute_eq, arcValue_val]
  change s.1 1 + (if (1 : ℝ) ≤ (if u then 1 else 0) then 1 else -1) *
    Real.sqrt (s.2 - (x - s.1 0) ^ 2) = _
  rw [show (if (1 : ℝ) ≤ (if u then 1 else 0) then (1 : ℝ) else -1) =
      (if u then 1 else -1) by cases u <;> simp]
  by_cases h : s.2 - (x - s.1 0) ^ 2 < 0
  · simp [Direct.arcOrdinate, h, Real.sqrt_eq_zero_of_nonpos h.le]
  · simp [Direct.arcOrdinate, h]

def acceptInput (s : Key) (u : Bool) (lo hi : ℝ) (p : Plane) : Fin 8 → ℝ :=
  ![p 0, lo, hi, s.1 0, s.1 1, s.2, if u then 1 else 0, p 1]

def acceptExpr : Expr 8 :=
  let x : Expr 8 := .load 0
  let y := arcValue x (.load 3) (.load 4) (.load 5) (.load 6)
  (Expr.strict (.load 1) x).both
    ((Expr.strict x (.load 2)).both (equal (.load 7) y))

def accept (s : Key) (u : Bool) (lo hi : ℝ) (p : Plane) : Bool :=
  test acceptExpr (acceptInput s u lo hi p)

theorem accept_eq (s : Key) (u : Bool) (lo hi : ℝ) (p : Plane) :
    accept s u lo hi p = decide (lo < p 0 ∧ p 0 < hi ∧ p 1 = Direct.arcOrdinate s u (p 0)) := by
  apply test_spec
  simp only [acceptExpr, Expr.yes_both, Expr.yes_strict, yes_equal, arcValue_val, Expr.val]
  rw [← ordinate_eq]
  simp only [ordinate, ordinateExpr, Expr.compute_eq, arcValue_val, Expr.val]
  rfl

/-- Worst-case scalar instruction count: both tests and both retained roots. -/
def wallWork : ℕ :=
  (wallTest true).code.length + (wallRoot true).code.length +
    (wallTest false).code.length + (wallRoot false).code.length

def ordinateWork : ℕ := ordinateExpr.code.length
def acceptWork : ℕ := acceptExpr.code.length

theorem wallWork_eq : wallWork = 302 := by
  rw [wallWork, Expr.code_length, Expr.code_length, Expr.code_length, Expr.code_length]
  decide

theorem ordinateWork_eq : ordinateWork = 20 := by
  rw [ordinateWork, Expr.code_length]
  decide

theorem acceptWork_eq : acceptWork = 67 := by
  rw [acceptWork, Expr.code_length]
  decide

end
end Lumii.PlaneCut.Ram.Edge
