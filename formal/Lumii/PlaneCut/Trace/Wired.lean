import Lumii.PlaneCut.Trace.Circuit
import Lumii.PlaneCut.Trace.Separable

/-! Separated terms with typed slot coefficients, evaluated by erasure. -/

namespace Lumii.PlaneCut.Trace
noncomputable section

variable {m : Mode} {K Q : Type} [Channels K]

abbrev Wired (m : Mode) (K Q : Type) [Channels K] := Calc m K × (Q → ℝ)

def erase (L : List (Wired m K Q)) : List (Term K Q) :=
  L.map fun t => (t.1.val, t.2)

theorem erase_cons (t : Wired m K Q) (L : List (Wired m K Q)) :
    erase (t :: L) = (t.1.val, t.2) :: erase L := rfl

theorem erase_length (L : List (Wired m K Q)) : (erase L).length = L.length := by
  simp [erase]

theorem erase_append (L M : List (Wired m K Q)) :
    erase (L ++ M) = erase L ++ erase M := by
  simp [erase]

def weave (L M : List (Wired m K Q)) : List (Wired m K Q) :=
  L.flatMap fun t => M.map fun u => (t.1.mul u.1, fun q => t.2 q * u.2 q)

theorem erase_weave (L M : List (Wired m K Q)) :
    erase (weave L M) = tensor (erase L) (erase M) := by
  simp only [erase, weave, tensor, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def]
  rfl

theorem weave_eval (L M : List (Wired m K Q)) :
    eval (erase (weave L M)) = fun k q => eval (erase L) k q * eval (erase M) k q := by
  rw [erase_weave, eval_tensor]

def delta (L : List (Wired m K Q)) (c : Calc m K) : List (Wired m (K × K) Q) :=
  L.map fun t =>
    let a := c.mul t.1
    (a.left.sub a.right, t.2)

theorem erase_delta (L : List (Wired m K Q)) (c : Calc m K) :
    erase (delta L c) = diffs (erase L) c.val := by
  simp only [erase, delta, diffs, List.map_map, Function.comp_def]
  rfl

theorem delta_eval (L : List (Wired m K Q)) (c : Calc m K) (p : K × K) (q : Q) :
    eval (erase (delta L c)) p q =
      c.val p.1 * eval (erase L) p.1 q - c.val p.2 * eval (erase L) p.2 q := by
  rw [erase_delta, eval_diffs]

theorem delta_length (L : List (Wired m K Q)) (c : Calc m K) :
    (delta L c).length = L.length := by
  simp [delta]

def externalize (L : List (Term K Q)) : List (Wired .external K Q) :=
  L.map fun t => (.given rfl t.1, t.2)

theorem erase_externalize (L : List (Term K Q)) : erase (externalize L) = L := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    change (t.1, t.2) :: erase (externalize L) = t :: L
    rw [ih]

end
end Lumii.PlaneCut.Trace
