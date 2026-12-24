import Lumii.PlaneCut.Reduce.Table
import Lumii.PlaneCut.Reduce.Machine
import Lumii.PlaneCut.Reduce.Meter
import Lumii.PlaneCut.Trace.Materialize

/-!
Use the direct two-family program for every merge, shortening step
and final sketch. The table is built once on each request. A halving
decision sees just the list rows and the previously oriented pairs.
-/

namespace Lumii.PlaneCut.Trace
noncomputable section
open scoped Classical
open Reduce

namespace Patterns
variable {K Q R : Type} [Channels K] {P : Test K Q} {S : Test K R}
variable (D : Patterns P) (B : Patterns S)

def table (L : List K) := D.recipe.mergeRows B.recipe L

def halveRows (L : List K) : List K × ℕ :=
  let t := D.table B L
  let r := Table.loopCounted L.length t.1 (adjacent L) []
  (r.1,t.2+r.2+4*(1+L.length))

theorem halveRows_eq (L : List K) :
    (D.halveRows B L).1 = (D.join B).halver.half L := by
  obtain ⟨eq,hn,_⟩ := D.materialize_spec B L
  change Table.loop L.length (D.table B L).1 (adjacent L) [] =
    retain L.length ((D.join B).masks L) (adjacent L) 0
  rw [table, Table.loop_eq_retain _ _ _ hn,← eq]
  rfl

theorem request_bound (L : List K) :
    let e := D.recipe.fullBudget B.recipe
    max (D.halveRows B L).2 (D.table B L).2 ≤
      (e.A+84) * ((1+((D.join B).masks L).card) * (1+L.length)^(e.d+3)) := by
  let e := D.recipe.fullBudget B.recipe
  let t := D.table B L
  let q := (1+((D.join B).masks L).card) * (1+L.length)^(e.d+3)
  obtain ⟨eq,hn,h⟩ := D.materialize_spec B L
  have hr : ((D.join B).masks L).card = t.1.length := by
    rw [← eq, List.toFinset_card_of_nodup hn, List.length_map]
    rfl
  have ht : t.2 ≤ e.A*q := by
    apply h.trans
    apply Nat.mul_le_mul_left
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega : e.d ≤ e.d+3))
      (Nat.le_mul_of_pos_left _ (by omega))
  have hk : (1+t.1.length)*(1+L.length)^3 ≤ q := by
    unfold q
    rw [hr]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hs : 1+L.length ≤ q :=
    le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) _) ((Nat.le_mul_of_pos_left _
      (show 0 < 1+t.1.length by omega)).trans hk)
  have hb : (Table.loopCounted L.length t.1 (adjacent L) []).2 ≤ 80*q := by
    have hh := Table.loop_charge_le L.length L.length t.1 (adjacent L) []
      (D.recipe.row_length B.recipe L) (by simpa using adjacent_le L)
    rw [mul_assoc] at hh
    exact hh.trans (Nat.mul_le_mul_left _ hk)
  change max (t.2+(Table.loopCounted L.length t.1 (adjacent L) []).2+4*(1+L.length))
    t.2 ≤ (e.A+84)*q
  rw [add_mul]
  omega

def machine : Machine (D.join B) where
  half := D.halveRows B
  finish := D.table B
  coeff := (D.recipe.fullBudget B.recipe).A+84
  deg := (D.recipe.fullBudget B.recipe).d+3
  same := D.halveRows_eq B
  masks L := (D.materialize_spec B L).1
  bound := D.request_bound B

def Correct {C : Catalogue K} (M : Machine C) (L : List K) : Prop :=
    let t := M.finish L
    (Table.supports t.1).toFinset = C.masks L ∧
      (Table.supports t.1).Nodup ∧ (∀ r ∈ t.1, r.length ≤ L.length) ∧
      (M.half L).1 = C.halver.half L

theorem machine_spec (L : List K) : Correct (D.machine B) L :=
  ⟨(D.machine B).masks L,(D.materialize_spec B L).2.1,
    D.recipe.row_length B.recipe L,(D.machine B).same L⟩

end Patterns

/-- Both geometric generators use direct coefficient circuits. -/
def engine : Machine catalogue := cellMasks.machine pairMasks

theorem table_spec (L : List Key) : Patterns.Correct engine L :=
  cellMasks.machine_spec pairMasks L

end
end Lumii.PlaneCut.Trace
