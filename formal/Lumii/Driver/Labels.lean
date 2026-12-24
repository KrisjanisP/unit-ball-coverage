import Lumii.Driver.Order
import Lumii.Driver.Rows

/-!
The output tape lists the zero-based labels in increasing order. The first
pass consumes the original rows and writes the membership bits backwards.
The return pass uses its countdown as the label of the next bit.
-/

open Lumii.Reduction

namespace Lumii.Driver
noncomputable section
open scoped Classical

variable {X A B : Type} [Pack A] [Pack B] {n : X → ℕ}

def order (n : X → ℕ) (x : X) := List.finRange (n x)

theorem order_all (n : X → ℕ) : Enumerates (order n) := fun x => fin_perm (n x)

def indices {m : ℕ} (f : Fin m → Bool) : List ℝ :=
  ((List.finRange m).filter f).map (fun i => (i.val:ℝ))

theorem labels (a : X → A) (b : (x : X) → Fin (n x) → B) (f : (x : X) → Fin (n x) → Bool)
    (hc : Circuit (fun t : Σ x, Fin (n x) => (a t.1,b t.1 t.2)) (fun t => f t.1 t.2)) :
    Flow 1 n (layout a (tape (order n) b))
      (fun x s => ⟨words (a x) ++ s,indices (f x),[],[]⟩) := by
  let t (x : X) := (n x:ℝ)
  let view (x : X) := (t x,a x)
  let V := tape (order n) b
  let F (x : X) := ((List.finRange (n x)).map (f x)).reverse
  have j := Circuit.refl view
  have init := header (j.fst.pair j) V 1
  have pass := forward (order n) view (blank X) (fun _ _ => ()) b f (fun _ _ => ())
    (fun _ _ _ => ()) (by
      let u := fun r : Σ x, Unit × Fin (n x) => (view r.1,r.2.1,(),b r.1 r.2.2)
      have i := Circuit.refl u
      have bit := (i.fst.snd.pair i.snd.snd.snd).trans
        (hc.pull (fun r : Σ x, Unit × Fin (n x) => ⟨r.1,r.2.2⟩))
      exact (Circuit.unit u).pair (bit.pair (Circuit.unit u)))
  have post := emit_run a F
  refine Flow.seq (v := fun x s =>
    ⟨t x :: (t x :: (words (a x) ++ s)),rows (V x),[],[]⟩)
    (init.congr ?_ ?_ ?_) (Flow.seq (v := fun x s =>
      ⟨t x :: (words (a x) ++ s),[],rows (F x),[]⟩)
      (pass.congr ?_ ?_ ?_) (post.congr ?_ ?_ ?_)) <;>
    intros <;> simp [len,order,layout,frame,V,t,view,F,blank,tape,emit_indices,indices]

def hits {m d : ℕ} (p : Fin m → Vec d) (r : Fin m → ℝ) (s : Fin m → Bool) (x : Vec d) :=
  fun i => decide (ballHit (p i) (r i) (s i) x)

theorem report {d : ℕ} (p : (x : X) → Fin (n x) → Vec d) (r : (x : X) → Fin (n x) → ℝ)
    (s : (x : X) → Fin (n x) → Bool) (w : (x : X) → Fin (n x) → ℝ)
    (z : X → Vec d × ℝ) :
    Flow 1 n (layout z (tape (order n) (ballRows p r s w)))
      (fun x suffix => ⟨words (z x) ++ suffix,indices (hits (p x) (r x) (s x) (z x).1),[],[]⟩) := by
  have i := Circuit.refl (fun t : Σ x, Fin (n x) => (z t.1,ballRows p r s w t.1 t.2))
  exact labels z (ballRows p r s w) (fun x => hits (p x) (r x) (s x) (z x).1)
    (i.snd.fst.ballHit i.snd.snd.fst i.snd.snd.snd.fst i.fst.fst).decide

end
end Lumii.Driver
