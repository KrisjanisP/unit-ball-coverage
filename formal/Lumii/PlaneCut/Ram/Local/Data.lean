import Lumii.PlaneCut.Ram.Local.Real

/-!
Use lists of numerical functions as local representatives. A series
preserves order and repetitions. A bunch represents just the underlying
finite set; the representative list is allowed to repeat elements.
-/

open Lumii.SphereChart
namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter

variable {E : Env} (p : Path E) {α β : Type*}

def Series (P : (E.Dom → α) → Prop) (L : E.Dom → List α) :=
  ∃ fs : List (E.Dom → α), (∀ f ∈ fs, P f) ∧
    ∀ᶠ x in p.F, L x = fs.map (fun f => f x)

def Bunch (P : (E.Dom → α) → Prop) (S : E.Dom → Finset α) :=
  ∃ L, Series p P L ∧ ∀ᶠ x in p.F, ∀ z, z ∈ S x ↔ z ∈ L x

def Same (P : (E.Dom → α) → Prop) :=
  ∀ ⦃a b⦄, P a → P b → Settled p (fun x => a x = b x)

def Both (P : (E.Dom → α) → Prop) (Q : (E.Dom → β) → Prop) (u : E.Dom → α × β) :=
  P (fun x => (u x).1) ∧ Q (fun x => (u x).2)

def Point (v : E.Dom → Plane) := ∀ i, Number p (fun x => v x i)
def Site (k : E.Dom → Key) := Both (Point p) (Number p) k

def Bound (s : E.Dom → Side) :=
  (∃ y, Number p y ∧ ∀ᶠ x in p.F, s x = .flat (y x)) ∨
  (∃ k u, Site p k ∧ ∀ᶠ x in p.F, s x = .arc (k x) u)

structure Region (c : E.Dom → Trapezoid) : Prop where
  lo : Number p (fun x => (c x).band.lo)
  hi : Number p (fun x => (c x).band.hi)
  bottom : Bound p (fun x => (c x).bottom)
  top : Bound p (fun x => (c x).top)

end
end Lumii.PlaneCut.Ram.Local
