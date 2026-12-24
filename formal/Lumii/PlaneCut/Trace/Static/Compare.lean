import Lumii.PlaneCut.Trace.Static.Stage
import Lumii.PlaneCut.Trace.Static.Lift

/-! Compile comparisons of static terms and relate them to their trace patterns. -/

namespace Lumii.PlaneCut.Trace.Static

variable {K Q : Type} [Channels K] {a b : Scalar K Q}

def Layer.base (K : Type) [Channels K] : Layer K where
  E := List (Calc .direct K)
  slot a := [a]
  param := [.lit .one]
  add := List.append
  mul := times
  pos := signs

def Layer.baseRep (K Q : Type) [Channels K] : (Layer.base K).Rep (Trace.base K Q) where
  rel := fun {_} x h => x = coeff h.val
  slot _ := rfl
  param _ := rfl
  add hx hy := by
    change _ ++ _ = coeff (_ ++ _)
    rw [coeff_append, hx, hy]
  mul hx hy := by
    change times _ _ = coeff (weave _ _)
    rw [coeff_weave, hx, hy]
  pos hx := by
    change Represents (signs _) _
    rw [hx]
    exact base_pos _

namespace Term

def lt (t u : Term K) : Code K :=
  let A := t (Layer.base K)
  let B := u A.next
  B.next.lt (B.lift A.value) B.value

def le (t u : Term K) : Code K := (u.lt t).neg

def eq (t u : Term K) : Code K := (t.le u).both (u.le t)

variable {t u : Term K} {v : Value a} {w : Value b}

theorem Rep.lt (ht : t.Rep v) (hu : u.Rep w) : Represents (t.lt u) (v.lt w) := by
  obtain ⟨r₁, _, h₁⟩ := ht (Layer.baseRep K Q)
  obtain ⟨r₂, lift₂, h₂⟩ := hu r₁
  exact r₂.lt (lift₂ h₁) h₂

theorem Rep.le (ht : t.Rep v) (hu : u.Rep w) : Represents (t.le u) (v.le w) :=
  (hu.lt ht).neg.copy fun _ _ => not_lt

theorem Rep.eq (ht : t.Rep v) (hu : u.Rep w) : Represents (t.eq u) (v.eq w) :=
  ((ht.le hu).both (hu.le ht)).copy fun _ _ => le_antisymm_iff.symm

end Term
end Lumii.PlaneCut.Trace.Static
