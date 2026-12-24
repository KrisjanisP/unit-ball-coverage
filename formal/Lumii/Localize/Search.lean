import Lumii.Localize.Core
import Lumii.Driver.Unit

/-!
Use the ordinary placement algorithm on each leaf, in local tape order.
The best pair is passed from one leaf to the next. The final zero offer
returns the origin on empty input and cannot displace a nonnegative winner.
-/

open Lumii.ScoreBound Lumii.Driver Lumii.PlaneCut Lumii.Reduction

namespace Lumii.Localize

variable {I : Type} {D d : ℕ}

abbrev Winner (D : ℕ) := Point D × ℝ

noncomputable section

def input (p : I → Point D) (w : I → ℝ) (i : I) : BallRow D :=
  (p i,1,true,w i)

def probe (d : ℕ) (p : I → Point (d+2)) (w : I → ℝ) (L : List I) : Winner (d+2) :=
  answer d (p ∘ L.get) (fun _ => 1) (fun _ => true) (w ∘ L.get)

def sweep (d : ℕ) (p : I → Point (d+2)) (w : I → ℝ) (U : List (List I))
    (z : Winner (d+2)) : Winner (d+2) :=
  U.foldl (fun r L => best r (probe d p w L)) z

def family (p : I → Point D) (L : List I) := leaves p (List.finRange D) L

def result (d : ℕ) (p : I → Point (d+2)) (w : I → ℝ) (L : List I) : Winner (d+2) :=
  best (sweep d p w (family p L) (0,-1)) (0,0)

def sorting (n : ℕ) := (n+1)*(Nat.clog 2 n+1)

def work (p : I → Point D) (J : List (Fin D)) (L : List I) :=
  sorting L.length + bill D (leaves p J L)

def deadline [Fintype I] (p : I → Point D) := sorting (Fintype.card I) + count p

end
end Lumii.Localize
