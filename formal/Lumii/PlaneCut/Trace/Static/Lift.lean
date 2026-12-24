import Lumii.PlaneCut.Trace.Static.Core
import Lumii.PlaneCut.Trace.Lift

/-! Compile strict signs from the ordered slot circuits alone. -/

namespace Lumii.PlaneCut.Trace.Static

variable {K Q : Type} [Channels K]

def coeff (L : List (Wired .direct K Q)) : List (Calc .direct K) :=
  L.map Prod.fst

def times (L M : List (Calc .direct K)) : List (Calc .direct K) :=
  L.flatMap fun t => M.map fun u => t.mul u

def diffs (L : List (Calc .direct K)) (c : Calc .direct K) :
    List (Calc .direct (K × K)) :=
  L.map fun t =>
    let a := c.mul t
    a.left.sub a.right

theorem coeff_append (L M : List (Wired .direct K Q)) :
    coeff (L ++ M) = coeff L ++ coeff M := by
  simp [coeff]

theorem coeff_weave (L M : List (Wired .direct K Q)) :
    coeff (weave L M) = times (coeff L) (coeff M) := by
  simp only [coeff, weave, times, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def]

theorem coeff_delta (L : List (Wired .direct K Q)) (c : Calc .direct K) :
    coeff (delta L c) = diffs (coeff L) c := by
  simp only [coeff, delta, diffs, List.map_map, Function.comp_def]

private def signsAux (n : ℕ) {K : Type} [Channels K] (L : List (Calc .direct K)) :
    Code K :=
  match n, L with
  | n + 1, t :: L =>
    let flat := (Code.slot (.sign .zero t)).both (signsAux n L)
    let pos := (Code.slot (.sign .pos t)).both
      (signsAux n (diffs L (.div (.lit .negOne) t))).pivot
    let neg := (Code.slot (.sign .neg t)).both
      (signsAux n (diffs L (.div (.lit .one) t))).pivot
    flat.either (pos.either neg)
  | _, _ => .slot (.bit false)

/-- Generate the direct recipe and both output bounds without query coordinates. -/
def signs (L : List (Calc .direct K)) : Code K := signsAux L.length L

private theorem signsAux_correct (n : ℕ) (L : List (Wired .direct K Q)) (hl : L.length = n) :
    Represents (signsAux n (coeff L)) (liftSign .direct Q n K L hl) := by
  induction n generalizing K with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    rfl
  | succ n ih =>
    cases L with
    | nil => simp at hl
    | cons t L =>
      have he : L.length = n := by simpa using hl
      have hd (c : Calc .direct K) :
          signsAux n (diffs (coeff L) c) =
            pack (liftSign .direct Q n (K × K) (delta L c) (by rw [delta_length, he])) := by
        rw [← coeff_delta]
        exact ih _ _
      change signsAux (n + 1) (t.1 :: coeff L) = _
      rw [signsAux, hd, hd, show signsAux n (coeff L) = _ from ih L he]
      rfl

theorem signs_correct (L : List (Wired .direct K Q)) :
    Represents (signs (coeff L)) (liftSign .direct Q L.length K L rfl) := by
  rw [signs, show (coeff L).length = L.length by simp [coeff]]
  exact signsAux_correct _ L rfl

theorem base_pos {a : Scalar K Q}
    (h : {L : List (Wired .direct K Q) // eval (erase L) = a}) :
    Represents (signs (coeff h.val)) ((base K Q).pos h) :=
  signs_correct h.val

end Lumii.PlaneCut.Trace.Static
