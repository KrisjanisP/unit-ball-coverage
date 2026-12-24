import Lumii.PlaneCut.Trace.Lift
import Lumii.PlaneCut.ConflictTest

/-! Trace calculations for planar expressions and finite candidate sets. -/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut.Trace
noncomputable section
open scoped Classical

variable {K Q : Type}

abbrev Position (K Q : Type) := K → Q → Plane

variable [Channels K]

structure Located (v : Position K Q) where
  coord : ∀ i : Fin 2, Value (fun k q => v k q i)

variable {v w : Position K Q} {a b : Scalar K Q}

def Located.centre : Located (Q := Q) (fun k : Key => fun _ => k.1) :=
  ⟨fun i => Value.slot (.coord i)⟩

def Located.param (x : Q → Plane) : Located (K := K) (fun _ q => x q) :=
  ⟨fun i => Value.param (fun q => x q i)⟩

def Located.xy (ha : Value a) (hb : Value b) : Located (fun k q => point (a k q) (b k q)) :=
  ⟨by
    intro i
    by_cases h : i = 0
    · subst i; exact ha
    · have h1 : i = 1 := by omega
      subst i; exact hb⟩

def Located.add (V : Located v) (W : Located w) : Located (fun k q => v k q + w k q) :=
  ⟨fun i => (V.coord i).add (W.coord i)⟩

def Located.sub (V : Located v) (W : Located w) : Located (fun k q => v k q - w k q) :=
  ⟨fun i => (V.coord i).sub (W.coord i)⟩

def Located.scale (V : Located v) (ha : Value a) : Located (fun k q => a k q • v k q) :=
  ⟨fun i => ha.mul (V.coord i)⟩

def Located.turn (V : Located v) : Located (fun k q => perp (v k q)) :=
  ⟨by
    intro i
    by_cases h : i = 0
    · subst i; exact (V.coord 1).neg
    · have h1 : i = 1 := by omega
      subst i; exact V.coord 0⟩

def Located.normSq (V : Located v) : Value (fun k q => ‖v k q‖^2) :=
  ((V.coord 0).sq.add (V.coord 1).sq).copy fun _ _ => (norm_sq_plane _).symm

def Located.eq (V : Located v) (W : Located w) : Patterns (fun k q => v k q = w k q) :=
  (((V.coord 0).eq (W.coord 0)).both ((V.coord 1).eq (W.coord 1))).copy (by
    intro k q
    constructor
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i
      · exact h0
      · exact h1
    · intro h; rw [h]; exact ⟨rfl, rfl⟩)

abbrev Candidates (K Q : Type) := K → Q → Finset Plane

/-- Eliminate an existential test on a bounded list by evaluating the
test on each candidate expression, keeping any admission guard. -/
def Hits (X : Candidates K Q) :=
  ∀ P : K → Q → Plane → Prop,
    (∀ v : Position K Q, Located v → Patterns (fun k q => P k q (v k q))) →
    Patterns (fun k q => ∃ x ∈ X k q, P k q x)

variable {X Y : Candidates K Q}

def Hits.one (V : Located v) : Hits (fun k q => {v k q}) :=
  fun P h => (h _ V).copy (by simp)

def Hits.insert (V : Located v) (B : Hits X) : Hits (fun k q => Insert.insert (v k q) (X k q)) :=
  fun P h => ((h _ V).either (B P h)).copy (by simp)

def Hits.pair (V : Located v) (W : Located w) : Hits (fun k q => {v k q, w k q}) :=
  Hits.insert V (Hits.one W)

def Hits.union (A : Hits X) (B : Hits Y) : Hits (fun k q => X k q ∪ Y k q) :=
  fun P h => ((A P h).either (B P h)).copy (by
    intro k q
    simp only [Finset.mem_union, or_and_right, exists_or])

def Hits.guard {R : Test K Q} (D : Patterns R) (A : Hits X) :
    Hits (fun k q => if R k q then ∅ else X k q) :=
  fun P h => (D.neg.both (A P h)).copy (by
    intro k q
    by_cases hr : R k q <;> simp [hr])

def Hits.filter (A : Hits X) (R : K → Q → Plane → Prop)
    (D : ∀ v : Position K Q, Located v → Patterns (fun k q => R k q (v k q))) :
    Hits (fun k q => (X k q).filter (R k q)) :=
  fun P h => (A (fun k q x => R k q x ∧ P k q x)
    (fun v V => (D v V).both (h v V))).copy (by simp [and_assoc])

end
end Lumii.PlaneCut.Trace
