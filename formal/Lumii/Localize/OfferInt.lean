import Lumii.ScoreBound.Ordered

/-! Signed integer scores for an ordered weight script. -/

namespace Lumii.Localize.Profile

open Lumii.WeightScript Lumii.ScoreBound

def evalInt {I : Type} : Expr I → (I → ℤ) → ℤ
  | .zero, _ => 0
  | .var i, w => w i
  | .add e f, w => evalInt e w + evalInt f w
  | .sub e f, w => evalInt e w - evalInt f w

theorem evalInt_cast {I : Type} (e : Expr I) (w : I → ℤ) :
    (evalInt e w : ℝ) = e.eval (fun i => (w i : ℝ)) := by
  induction e <;> simp [evalInt, Expr.eval, *]

open scoped Classical in
/-- Stream the offers in order. Only the state passes from one branch of
`seq` to the next. The existing `bank` mask uses classical membership. -/
noncomputable def feed {X S I : Type} (step : S → X × ℤ → S) (Q : Code X I)
    (w : I → ℤ) (b : ℤ) (s : S) : S :=
  match Q with
  | .nop => s
  | .offer x => step s (x, b)
  | .seq p q => feed step q w b (feed step p w b s)
  | .bump d p => feed step p w (b + evalInt d w) s
  | .bank T f p => feed step p (fun j => if j ∈ T then evalInt (f j) w else 0) b s

open scoped Classical in
/-- The point and signed integer score of each offer, in execution order. -/
noncomputable def intOffers {X I : Type} (Q : Code X I) (w : I → ℤ) (b : ℤ) : List (X × ℤ) :=
  match Q with
  | .nop => []
  | .offer x => [(x, b)]
  | .seq p q => intOffers p w b ++ intOffers q w b
  | .bump d p => intOffers p w (b + evalInt d w)
  | .bank T f p => intOffers p (fun j => if j ∈ T then evalInt (f j) w else 0) b

theorem offers_cast {X I : Type} (Q : Code X I) (w : I → ℤ) (b : ℤ) :
    (intOffers Q w b).map (fun u => (u.1, (u.2 : ℝ))) =
      offers Q (fun i => (w i : ℝ)) (b : ℝ) := by
  classical
  revert w b
  induction Q <;> intro w b
  case nop => rfl
  case offer => rfl
  case seq p q ihp ihq =>
    rw [intOffers, offers, List.map_append, ihp, ihq]
  case bump d p ih =>
    rw [intOffers, offers, ih, Int.cast_add, evalInt_cast]
  case bank J K T f p ih =>
    rw [intOffers, offers, ih]
    apply congrArg (fun v => offers p v (b : ℝ))
    funext j
    by_cases hj : j ∈ T <;> simp [hj, evalInt_cast]

theorem feed_eq {X S I : Type} (step : S → X × ℤ → S) (Q : Code X I)
    (w : I → ℤ) (b : ℤ) (s : S) :
    feed step Q w b s = (intOffers Q w b).foldl step s := by
  revert w b s
  induction Q <;> intro w b s <;>
    simp only [feed, intOffers, List.foldl_append, List.foldl_cons, List.foldl_nil, *]

theorem intOffers_length {X I : Type} (Q : Code X I) (w : I → ℤ) (b : ℤ) :
    (intOffers Q w b).length ≤ Q.cost := by
  revert w b
  induction Q <;> intro w b
  case nop => exact le_rfl
  case offer => exact le_rfl
  case seq p q ihp ihq =>
    rw [intOffers, List.length_append, Code.cost]
    exact Nat.add_le_add (ihp w b) (ihq w b)
  case bump d p ih =>
    rw [intOffers, Code.cost]
    exact (ih _ _).trans (Nat.le_add_left _ _)
  case bank J K T f p ih =>
    rw [intOffers, Code.cost]
    exact (ih _ _).trans (Nat.le_add_left _ _)

end Lumii.Localize.Profile
