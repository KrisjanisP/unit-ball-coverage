import Lumii.PlaneCut.Trace.Patterns

/-! Sums of products of a slot coefficient and a query coefficient. -/

namespace Lumii.PlaneCut.Trace
noncomputable section

variable {K Q : Type}

abbrev Term (K Q : Type) := (K → ℝ) × (Q → ℝ)

def eval (L : List (Term K Q)) : Scalar K Q :=
  fun k q => (L.map fun t => t.1 k * t.2 q).sum

theorem eval_cons (t : Term K Q) (L : List (Term K Q)) (k : K) (q : Q) :
    eval (t :: L) k q = t.1 k * t.2 q + eval L k q := by
  simp [eval]

theorem eval_nil (k : K) (q : Q) : eval ([] : List (Term K Q)) k q = 0 := by
  simp [eval]

def tensor (L M : List (Term K Q)) : List (Term K Q) :=
  L.flatMap fun t => M.map fun u => (fun k => t.1 k * u.1 k, fun q => t.2 q * u.2 q)

theorem eval_append (L M : List (Term K Q)) :
    eval (L ++ M) = fun k q => eval L k q + eval M k q := by
  funext k q
  simp [eval]

theorem eval_tensor (L M : List (Term K Q)) :
    eval (tensor L M) = fun k q => eval L k q * eval M k q := by
  funext k q
  induction L with
  | nil => simp [tensor, eval]
  | cons t L ih =>
    have h : eval (M.map fun u => (fun k => t.1 k * u.1 k, fun q => t.2 q * u.2 q)) k q =
        (t.1 k * t.2 q) * eval M k q := by
      clear ih
      induction M with
      | nil => simp [eval]
      | cons u M ih => simp only [List.map_cons, eval_cons] at *; rw [ih]; ring
    simp only [tensor, List.flatMap_cons, eval_append, eval_cons] at *
    rw [h, ih]
    ring

def diffs (L : List (Term K Q)) (c : K → ℝ) : List (Term (K × K) Q) :=
  L.map fun t => (fun p => c p.1 * t.1 p.1 - c p.2 * t.1 p.2, t.2)

theorem eval_diffs (L : List (Term K Q)) (c : K → ℝ) (p : K × K) (q : Q) :
    eval (diffs L c) p q = c p.1 * eval L p.1 q - c p.2 * eval L p.2 q := by
  induction L with
  | nil => simp [diffs, eval]
  | cons t L ih =>
    simp only [diffs, List.map_cons, eval_cons] at *
    rw [ih]
    ring

end
end Lumii.PlaneCut.Trace
