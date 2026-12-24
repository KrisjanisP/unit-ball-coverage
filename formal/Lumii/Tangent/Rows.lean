import Lumii.Tangent.Pair
import Lumii.Tangent.Copies
import Lumii.Tangent.GapScan
import Lumii.Reduction.CapBase

/-!
Use two rows per input label, in the order false, true. For a regular cap
these are copies of one side of a circle. For a finite singleton both
rows belong to the translated copy. Other labels have zero side weights.
-/

open Lumii.SphereChart Lumii.CapTransfer Lumii.SphereDepth
open scoped Classical

namespace Lumii.Tangent
noncomputable section

variable {I : Type} (a : I → Space) (b w : I → ℝ) (r : ℝ)

abbrev active (i : I) := IsSingleton a b i ∧ tip (a i) ≠ north

def slot (i : I) := if active a b i then project (tip (a i)) else (0 : Plane)
def mass (i : I) := if active a b i then w i else 0

theorem inactive {i : I} (h : IsRegular a b i) : ¬ active a b i := by
  intro hs
  exact (abs_lt.mp h).2.ne hs.1.2

def arm (r : ℝ) (k : Bool) := if k then r else r/2

def baseCenter (j : I × Bool) :=
  if IsRegular a b j.1 then regCenter a b j.1
  else moveX (slot a b j.1) (arm r j.2)

def square (j : I × Bool) :=
  if IsRegular a b j.1 then regRadiusSq a b j.1 else (arm r j.2)^2

def inside (j : I × Bool) :=
  if IsRegular a b j.1 then regInside a b w j.1 else if j.2 then 0 else mass a b w j.1

def exterior (j : I × Bool) :=
  if IsRegular a b j.1 then regOutside a b w j.1 else if j.2 then mass a b w j.1 else 0

theorem positive (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) (hr : 0 < r)
    (j : I × Bool) : 0 < square a b r j := by
  unfold square
  split
  · rename_i h
    exact radiusSq_pos _ _ h (hoff _ h)
  · apply pow_pos
    unfold arm
    split <;> positivity

theorem original (j : I × Bool) :
    let p := (inside a b w j, exterior a b w j)
    p = (w j.1, 0) ∨ p = (0, w j.1) ∨ p = (0, 0) := by
  dsimp only [inside, exterior, regInside, regOutside, mass]
  split_ifs <;> simp

theorem nonnegative (hw : ∀ i, 0 ≤ w i) (j : I × Bool) :
    0 ≤ inside a b w j ∧ 0 ≤ exterior a b w j := by
  let p := (inside a b w j, exterior a b w j)
  change 0 ≤ p.1 ∧ 0 ≤ p.2
  rcases original a b w j with h|h|h <;> rw [show p = _ from h] <;> simp [hw]

variable [Fintype I]

def fence := OneCall.bound (fun i => baseCenter a b r (i,true)) (fun i => square a b r (i,true))
def shift := OneCall.offset (fence a b r)

def center (j : I × Bool) :=
  if IsRegular a b j.1 ∧ j.2 = false then baseCenter a b r j
  else baseCenter a b r j + shift a b r

def depth := circleScore (center a b r) (square a b r) (inside a b w) (exterior a b w)

def farWeight := ∑ i, if IsRegular a b i then regOutside a b w i else 0
def total := ∑ i, mass a b w i
def hits (x : Plane) := ∑ i, if slot a b i = x then mass a b w i else 0
def extra (x : Plane) := ∑ i, pair (slot a b i) r (mass a b w i) x
def second (x : Plane) := regularSideWeight a b w x + extra a b w r x

def scale (L : List I) := radius (L.map (slot a b))

omit [Fintype I] in
theorem scale_spec (L : List I) (hL : ∀ i, i ∈ L) :
    0 < scale a b L ∧ ∀ i j, slot a b i ≠ slot a b j →
      4 * scale a b L < dist (slot a b i) (slot a b j) :=
  ⟨radius_pos _, fun i j h => radius_sep _ (List.mem_map_of_mem (hL i))
    (List.mem_map_of_mem (hL j)) h⟩

end
end Lumii.Tangent
