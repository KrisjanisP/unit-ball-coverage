import Lumii.ScoreBound.Grid

/-!
The parameter counts sets of labels fitting in a common closed unit ball.
The algorithm forms lists by sorting and scanning. It does not enumerate
these sets or need the parameter as input.
-/

open Lumii.ScoreBound
namespace Lumii.Localize
noncomputable section
open scoped Classical

variable {I : Type} {D : ℕ}

def feasible (p : I → Point D) (s : Finset I) : Finset (Finset I) :=
  (s.powersetCard D).filter (fun t => ∃ x : Point D, ∀ i ∈ t, dist x (p i) ≤ 1)

def count [Fintype I] (p : I → Point D) : ℕ := (feasible p Finset.univ).card

def ordered (v : I → ℝ) (L : List I) : List I :=
  L.mergeSort (fun i j => decide (v i ≤ v j))

def front (v : I → ℝ) (i : I) (L : List I) : List I :=
  i :: L.takeWhile (fun j => decide (v j ≤ v i + 4))

def rest (v : I → ℝ) (i : I) (L : List I) : List I :=
  L.dropWhile (fun j => decide (v j ≤ v i + 2))

theorem rest_length (v : I → ℝ) (i : I) (L : List I) : (rest v i L).length ≤ L.length :=
  List.length_dropWhile_le _ _

def windows (v : I → ℝ) : List I → List (List I)
  | [] => []
  | i :: L => front v i L :: windows v (rest v i L)
termination_by L => L.length
decreasing_by exact Nat.lt_succ_of_le (rest_length v i L)

def strips (v : I → ℝ) (L : List I) := windows v (ordered v L)

def leaves (p : I → Point D) : List (Fin D) → List I → List (List I)
  | [], L => [L]
  | j :: J, L => (strips (fun i => p i j) L).flatMap (leaves p J)

def mass (D : ℕ) (U : List (List I)) : ℕ := (U.map (fun L => L.length ^ D)).sum

def bill (D : ℕ) (U : List (List I)) : ℕ := (U.map (fun L => (L.length+1) ^ D)).sum

def boxed (p : I → Point D) (s : Finset I) : Prop :=
  ∀ j, ∃ a : ℝ, ∀ i ∈ s, a ≤ p i j ∧ p i j ≤ a+4

end
end Lumii.Localize
