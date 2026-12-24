import Lumii.Driver.AnchorMatching
import Lumii.Driver.BatchCall
import Lumii.Driver.OnTable
import Lumii.Driver.SlotScan
import Lumii.Driver.TwoScans

/-!
The active tape stores n numbered records. For one anchor, each record
temporarily gives way to 64 cap rows. The cap routine sees a length of
64n; on its return the original n records are restored.
-/

open Lumii.SphereChart Lumii.Reduction

namespace Lumii.Driver.Consensus
noncomputable section

variable {X : Type} {n : X → ℕ} (p q : (x : X) → Fin (n x) → Space)

theorem trial_machine (a : X → Space) :
    Computes 2 a (tape (order n) (fun x => numbered (p x) (q x)))
      (fun x => trial (p x) (q x) (a x)) := by
  let c (x : X) := localRow (p x) (q x) (a x)
  let batch (x : X) (i : Fin (n x)) := slots (a x) (p x i) (q x)
  let d (x : X) := direction (p x) (q x) (a x)
  let L (x : X) := slotOrder (n x)
  have cap : Computes 2 (blank X) (tape L c) d :=
    capMachine (I := fun x => Fin (n x) × Fin 64) L (fun x => slot_order (n x))
      (fun x e => (c x e).1) (fun x e => (c x e).2.1) (fun x e => (c x e).2.2)
      (fun x e => slots_nonneg (a x) (p x e.1) (q x) e.2)
  have solve : Computes 2 a (tape (order n) batch) d :=
    Computes.onBatches (n := n) (b := batch) (cap.before (Circuit.unit a))
  have choose := Computes.onTable (n := n) (b := fun x => numbered (p x) (q x))
    (c := batch) solve (slot_lookup p q a)
  have i := Circuit.refl (fun x => (a x,d x))
  exact choose.after ((i.fst.vadd i.snd.fst).pair i.snd.snd)

theorem match_search :
    Flow 4 n (layout (blank X) (tape (order n) (fun x i => (p x i,q x i))))
      (layout (fun x => matchResult (p x) (q x))
        (tape (order n) (fun x => numbered (p x) (q x)))) := by
  let b (x : X) := numbered (p x) (q x)
  let pair (x : X) (i : Fin (n x)) := (p x i,q x i)
  have i := Circuit.refl (fun t : Σ x, Fin (n x) => ((),pair t.1 t.2,(t.2.val:ℝ)))
  have first := indexed (n := n) (a := blank X) (b := pair) (c := b) i.snd
  let offer (x : X) (i j : Fin (n x)) := trial (p x) (q x) (q x j - p x i)
  let Y := Σ x, Fin (n x) × Fin (n x)
  let v (t : Y) := q t.1 t.2.2 - p t.1 t.2.1
  let view (t : Y) := (b t.1 t.2.1,b t.1 t.2.2)
  have j := Circuit.refl view
  have call := trial_machine (n := fun t : Y => n t.1)
    (fun t => p t.1) (fun t => q t.1) v
  have body := call.before (j.snd.fst.snd.vsub j.fst.fst.fst)
  have run := twoScans (n := n) (b := b) (offer := offer)
    ((Circuit.vzero (blank X) 3).pair (Circuit.zero (blank X))) body
  exact (first.weaken (by decide : 1 ≤ 4)).seq
    (Flow.congr run (by simp [len,order]) (fun _ _ => rfl) (fun _ _ => rfl))

end
end Lumii.Driver.Consensus
