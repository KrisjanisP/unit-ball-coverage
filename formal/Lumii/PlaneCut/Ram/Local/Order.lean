import Lumii.PlaneCut.Ram.Local.Geo
import Lumii.PlaneCut.Ram.Local.Series
import Lumii.PlaneCut.Ram.Local.Sort
import Lumii.PlaneCut.Wall.Emit

/-! Settle lexicographic comparisons and preserve the order of emitted words. -/

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter Wall

def Ordered {E : Env} (p : Path E) {α : Type} [r : Rank α]
    (P : (E.Dom → α) → Prop) :=
  ∀ ⦃a b⦄, P a → P b → Settled p (fun x => r.order.le (a x) (b x))

variable {E : Env} {p : Path E}

theorem Number.ordered (p : Path E) : Ordered p (Number p) :=
  fun _ _ => Number.le

theorem Bound.ordered (p : Path E) : Ordered p (Bound p) :=
  fun _ _ => Bound.le

theorem Ordered.both {α β : Type} [r : Rank α] [s : Rank β]
    {P : (E.Dom → α) → Prop} {Q : (E.Dom → β) → Prop}
    (hp : Ordered p P) (hq : Ordered p Q) : Ordered p (Both P Q) := by
  intro a b ha hb
  let : LinearOrder α := r.order
  let : LinearOrder β := s.order
  have hab : Settled p (fun x => (a x).1 ≤ (b x).1) := hp ha.1 hb.1
  have hba : Settled p (fun x => (b x).1 ≤ (a x).1) := hp hb.1 ha.1
  have heq : Settled p (fun x => (a x).1 = (b x).1) :=
    (hab.and hba).congr (Eventually.of_forall fun _ => le_antisymm_iff.symm)
  have hlt : Settled p (fun x => (a x).1 < (b x).1) :=
    hba.not.congr (Eventually.of_forall fun _ => not_le)
  have hle : Settled p (fun x => (a x).2 ≤ (b x).2) := hq ha.2 hb.2
  exact (hlt.or (heq.and hle)).congr (Eventually.of_forall fun x => by
    change _ ↔ toLex (a x) ≤ toLex (b x)
    exact Prod.Lex.le_iff.symm)

theorem Bunch.emitWords {α β : Type} [Rank α] {P : (E.Dom → α) → Prop}
    {S : E.Dom → Finset α} (h : Bunch p P S) (ho : Ordered p P)
    (f : ∀ x, ↥(S x) → β) {n : ℕ} (w : β → Fin n → ℝ) (g : α → Fin n → ℝ)
    (he : ∀ x z, w (f x z) = g z.val)
    (hg : ∀ a, P a → ∀ i, Number p (fun x => g (a x) i)) :
    Frozen p (fun x => (Wall.emit (S x) (f x)).length) ∧
      Series p (Number p) (fun x => flatten w (Wall.emit (S x) (f x))) := by
  have hr := h.records ho
  refine ⟨hr.length.congr (Eventually.of_forall fun x => ?_), ?_⟩
  · simp only [Wall.emit, List.length_map]
  · have hs := hr.flatMap (Q := Number p) (fun _ z => List.ofFn (g z))
        (fun a ha => Series.ofFn (fun x => g (a x)) (hg a ha))
    exact hs.congr (Eventually.of_forall fun x => by
      simp only [flatten, Wall.emit, List.flatMap_def, List.map_map, Function.comp_def, he])

end
end Lumii.PlaneCut.Ram.Local
