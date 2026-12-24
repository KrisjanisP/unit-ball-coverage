import Lumii.Driver.Batch
import Lumii.Driver.LocalCaps
import Lumii.Driver.Lookup

/-! One numbered scan selects the source, and one more scan produces
all the cap rows for that source at a given displacement. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus
noncomputable section
open scoped Classical

def numbered {n : ℕ} (p q : Fin n → Space) (i : Fin n) :=
  ((p i,q i), (i.val:ℝ))

variable {X A : Type} [Pack A] {n : X → ℕ} {a : X → A}
  {p q : (x : X) → Fin (n x) → Space}

private theorem circuit_insert {r : X → Slots} {z : X → Space}
    (hz : Circuit a z) (hr : Circuit a r) :
    Circuit a (fun x => insertCap (z x) (r x)) := by
  apply Circuit.batch.mpr
  intro b
  have cap := hz.pair ((hz.norm.sq.div (Circuit.two a)).pair (Circuit.one a))
  exact (bin_test hz (binMap b)).cond cap (Circuit.batch.mp hr b)

theorem slot_scan {v s : X → Space} (hv : Circuit a v) (hs : Circuit a s) :
    Computes 1 a (tape (order n) (fun x => numbered (p x) (q x)))
      (fun x => slots (v x) (s x) (q x)) := by
  have init : Circuit a (fun _ => vacant) := Circuit.batch.mpr fun _ =>
    (Circuit.vzero a 3).pair ((Circuit.zero a).pair (Circuit.zero a))
  refine accumulate (order n) (fun x r j => insertCap (q x j - s x - v x) r) init ?_
  let U := Σ x, Slots × Fin (n x)
  let view (t : U) := (a t.1,t.2.1,numbered (p t.1) (q t.1) t.2.2)
  have i := Circuit.refl view
  have src := i.fst.trans (hs.pull (fun t : U => t.1))
  have anchor := i.fst.trans (hv.pull (fun t : U => t.1))
  exact circuit_insert ((i.snd.snd.fst.snd.vsub src).vsub anchor) i.snd.fst

theorem slot_lookup (p q : (x : X) → Fin (n x) → Space) (v : X → Space) :
    Computes 1 (fun t : Σ x, Fin (n x) => (v t.1,(t.2.val:ℝ)))
      (fun t => tape (order n) (fun x => numbered (p x) (q x)) t.1)
      (fun t => slots (v t.1) (p t.1 t.2) (q t.1)) := by
  let U := Σ x, Fin (n x)
  let a (t : U) := (v t.1,(t.2.val:ℝ))
  let pair (t : U) (j : Fin (n t.1)) := (p t.1 j,q t.1 j)
  have i := Circuit.refl a
  have src := lookup (n := fun t : U => n t.1) (b := pair)
    (i.fst.pair i.fst) (fun t => t.2) i.snd
  have args := Circuit.refl (fun t : U => (a t,pair t t.2))
  exact src.bind (slot_scan (n := fun t : U => n t.1)
    (p := fun t => p t.1) (q := fun t => q t.1) args.fst.fst args.snd.fst)

end
end Lumii.Driver.Consensus
