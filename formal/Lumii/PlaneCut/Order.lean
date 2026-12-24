import Lumii.PlaneCut.Boundary

/-!
Compare the centre's x-coordinate, then y, then the squared radius
for padding and pool scans. Use the same coordinate order to break
ties at leaves. `toList` occurs only in a permutation certificate.
-/

namespace Lumii.PlaneCut
noncomputable section

class Listing (K : Type*) where
  enumerate : Finset K → List K
  perm : ∀ F, (enumerate F).Perm F.toList

namespace Listing
variable {K : Type*} [Listing K]

@[simp] theorem mem {x : K} {F : Finset K} : x ∈ enumerate F ↔ x ∈ F :=
  (perm F).mem_iff.trans Finset.mem_toList

@[simp] theorem length (F : Finset K) : (enumerate F).length = F.card :=
  (perm F).length_eq.trans (Finset.length_toList F)

theorem nodup (F : Finset K) : (enumerate F).Nodup := (perm F).nodup_iff.mpr F.nodup_toList

theorem ne_nil {F : Finset K} (h : F.Nonempty) : enumerate F ≠ [] :=
  List.ne_nil_of_length_pos ((length F).symm ▸ h.card_pos)

def keyTuple (k : Key) : ℝ ×ₗ (ℝ ×ₗ ℝ) := toLex (k.1 0, toLex (k.1 1, k.2))

theorem keyTuple_injective : Function.Injective keyTuple := by
  intro k l he
  have h := toLex.injective he
  have h0 : k.1 0 = l.1 0 := congrArg Prod.fst h
  have h' : (k.1 1, k.2) = (l.1 1, l.2) := toLex.injective (congrArg Prod.snd h)
  have h1 := congrArg Prod.fst h'
  have hr := congrArg Prod.snd h'
  refine Prod.ext ?_ hr
  ext i
  fin_cases i
  · exact h0
  · exact h1

@[instance_reducible] def ofOrder (α : Type*) [LinearOrder α] : Listing α :=
  ⟨fun F => F.sort (· ≤ ·), fun F => F.sort_perm_toList (· ≤ ·)⟩

theorem ordered {α : Type*} [LinearOrder α] (F : Finset α) :
    ((ofOrder α).enumerate F).Pairwise (· ≤ ·) :=
  Finset.pairwise_sort _ _

instance keys : Listing Key := @ofOrder Key (LinearOrder.lift' keyTuple keyTuple_injective)

theorem key_order (F : Finset Key) :
    (enumerate F).Pairwise (fun a b => keyTuple a ≤ keyTuple b) :=
  @ordered Key (LinearOrder.lift' keyTuple keyTuple_injective) F

open Lumii.SphereChart

def pointTuple (p : Plane) : ℝ ×ₗ ℝ := toLex (p 0,p 1)

theorem pointTuple_injective : Function.Injective pointTuple := by
  intro p q he
  have h : (p 0,p 1) = (q 0,q 1) := toLex.injective he
  ext i
  fin_cases i
  · exact (Prod.mk.inj h).1
  · exact (Prod.mk.inj h).2

instance points : Listing Plane := @ofOrder Plane (LinearOrder.lift' pointTuple pointTuple_injective)

theorem point_order (F : Finset Plane) :
    (enumerate F).Pairwise (fun a b => pointTuple a ≤ pointTuple b) :=
  @ordered Plane (LinearOrder.lift' pointTuple pointTuple_injective) F

end Listing
end
end Lumii.PlaneCut
