import Lumii.PlaneCut.Run

/-!
Use a lexicographic scan of drawing records, including the subtype
carrying proofs of membership. The order never compares those proofs.
-/

namespace Lumii.PlaneCut.Wall
noncomputable section

class Rank (α : Type) where
  order : LinearOrder α

instance : Rank ℝ := ⟨inferInstance⟩

instance {α β : Type} [a : Rank α] [b : Rank β] : Rank (α × β) := by
  letI : LinearOrder α := a.order
  letI : LinearOrder β := b.order
  exact ⟨LinearOrder.lift' (toLex : α × β → α ×ₗ β) toLex.injective⟩

def sideTuple : Side → ℝ ×ₗ (ℝ ×ₗ (ℝ ×ₗ ℝ))
  | .flat y => toLex (0, toLex (y, toLex (0,0)))
  | .arc k u => toLex (if u then 1 else 2, Listing.keyTuple k)

theorem sideTuple_injective : Function.Injective sideTuple := by
  intro s t h
  cases s with
  | flat y =>
    cases t with
    | flat z =>
      have he := (Prod.mk.inj (toLex.injective h)).2
      exact congrArg Side.flat (Prod.mk.inj (toLex.injective he)).1
    | arc l v =>
      have he := (Prod.mk.inj (toLex.injective h)).1
      cases v <;> norm_num at he
  | arc k u =>
    cases t with
    | flat z =>
      have he := (Prod.mk.inj (toLex.injective h)).1
      cases u <;> norm_num at he
    | arc l v =>
      obtain ⟨e,hk⟩ := Prod.mk.inj (toLex.injective h)
      have eq := Listing.keyTuple_injective hk
      subst l
      cases u <;> cases v <;> first | rfl | norm_num at e

instance : Rank Side := ⟨LinearOrder.lift' sideTuple sideTuple_injective⟩

variable {α : Type} [a : Rank α]

@[instance_reducible] def recordOrder (S : Finset α) : LinearOrder ↥S := by
  letI : LinearOrder α := a.order
  exact LinearOrder.lift' Subtype.val Subtype.val_injective

instance records (S : Finset α) : Listing ↥S := @Listing.ofOrder ↥S (recordOrder S)

theorem record_order (S : Finset α) :
    (Listing.enumerate S.attach).Pairwise (fun z w => a.order.le z.val w.val) :=
  @Listing.ordered ↥S (recordOrder S) S.attach

end
end Lumii.PlaneCut.Wall
