import Lumii.PlaneCut.Ram.Generator.Scalar
import Lumii.PlaneCut.Ram.Generator.Enum
import Lumii.PlaneCut.Ram.Generator.Emit
import Lumii.PlaneCut.Trace.Materialize

/-!
Structural compilation of every direct recipe. A recursive pivot
enumerates the square of the current slot list in the inner program.
Its outer pivot is a live argument, not a literal in the ROM.
-/

namespace Lumii.PlaneCut.Ram.Generator
noncomputable section
open Input Pad Trace

variable {K : Type} [Channels K]

def Fields (K : Type) [Channels K] : View K := fun E k => Slot E k

theorem fields_stable : Stable (Fields K) := by
  intro E D a u ha hu
  exact Slot.reindex ha hu

theorem readable_stable : Stable (Readable K) := by
  intro E D a u ha hu
  exact Readable.reindex ha hu

theorem list_square {F : List Key → List K} (h : Lists (Fields K) F) :
    Lists (Fields (K × K)) (fun L => F L ×ˢ F L) := by
  have hr := h.product (R := Fields (K × K)) h fields_stable Prod.mk
    (fun _ _ _ a b => Slot.pair a b)
  have he (L : List Key) :
      (F L ×ˢ F L).map (fun p => (p.1,p.2)) = F L ×ˢ F L :=
    List.map_id _
  simpa only [he] using hr

theorem list_bit (b : Bool) : Lists (Readable K) (fun _ => [.bit b]) :=
  Lists.const _ fun E => atom E (.bit b)

theorem list_recipe (a : Recipe .direct K) {F : List Key → List K} (h : Lists (Fields K) F) :
    Lists (Readable K) (fun L => a.build (F L)) := by
  induction a with
  | one g => exact Lists.const _ (fun E => atom E g)
  | wild => exact (list_bit true).append (list_bit false)
  | neg a ih =>
    exact (ih h).map Gate.neg (fun _ _ hg D u hu k hk => (hg D u hu k hk).neg)
  | pair j a b ia ib =>
    exact (ia h).product (ib h) readable_stable (Gate.combine j)
      (fun _ _ _ ha hb D u hu k hk => Bit.combine j (ha D u hu k hk) (hb D u hu k hk))
  | pivot a ih =>
    refine (list_bit false).append (h.product (ih (list_square h)) fields_stable Gate.fix ?_)
    intro E y g hy hg D u hu k hk
    exact (hg D u hu _ (hk.pair (Slot.reindex hy hu))).neg

theorem list_gates (a : Recipe .direct Key) :
    Lists (Readable Key) (fun L => a.build L) :=
  list_recipe a (Lists.bindKeys newest)

theorem raw (a : Recipe .direct Key) :
    Feasible nil (fun _ L => a.rows L) := by
  have h := list_gates a nil (fun _ g L => [L.filter g.read])
    (fun _ _ _ _ hg => hg.tests.singleton)
  apply h.congr
  intro _ L
  simp only [Recipe.rows]
  induction a.build L with
  | nil => rfl
  | cons g X ih => rw [List.flatMap_cons,List.singleton_append,List.map_cons,ih]

end
end Lumii.PlaneCut.Ram.Generator
