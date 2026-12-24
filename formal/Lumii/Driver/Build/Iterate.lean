import Lumii.Driver.Build.Cycle
import Lumii.Driver.Build.Tape
import Lumii.Driver.Build.Arithmetic
import Lumii.Driver.Iterate

/-!
Fold over the row labels with one saved copy of the input. Each iteration
can consult the entire input, including when it runs another fold.
-/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver.Build

variable {X A B H : Type} [Pack A] [Pack B] [Pack H]
  {I : X → Type} {a : X → A} {b : (x : X) → I x → B} {h : X → H} {k : ℕ}

def Cmd.iterate (p : Cmd (A × H × B) H) : Cmd (A × H) H :=
  let i := Net.refl ((A × H) × B)
  let n := Net.refl ℝ
  let finish := (Net.refl (A × H)).snd.compute
  ⟨i.snd.backup.seq ((n.pair n).header.seq (p.cycle.seq finish.part))⟩

theorem iterate {p : Cmd (A × H × B) H}
    (L : (x : X) → List (I x)) (step : (x : X) → H → I x → H)
    (hc : p.Rep k (fun t : Σ x, H × I x => (a t.1,t.2.1,b t.1 t.2.2))
      (fun t => tape L b t.1) (fun t => step t.1 t.2.1 t.2.2)) :
    p.iterate.Rep (k+1) (fun x => (a x,h x)) (tape L b)
      (fun x => (L x).foldl (step x) (h x)) := by
  let V := tape L b
  let init x := (a x,h x)
  let final x := (a x,(L x).foldl (step x) (h x))
  have pre := Build.backup (a := init) (b := b) (c := b) L
    (Net.Rep.refl (fun t : Σ x, I x => (init t.1,b t.1 t.2))).snd
  have i := Net.Rep.refl (fun x => ((V x).length : ℝ))
  have dup := ((i.pair i).header V (k+1)).spare
    (fun x => words (init x) ++ rows (V x)) (width (A × H) + width B) (by
      intro x
      simp only [List.length_append,words_length,rows_length,len,Nat.add_mul,Nat.mul_succ]
      omega)
  have he : Executes (k+1) (len V) (saved init V V)
      (fun x s => Part.counted (L x).length (frame (init x) (V x) (rows (V x) ++ s)))
      ((Net.refl ℝ).pair (Net.refl ℝ)).header := by
    refine dup.congr (fun _ => rfl) ?_ ?_ <;> intros <;>
      simp [init,saved,frame,Part.counted,V]
  have main := (Build.cycle L a b h step hc).congr
    (m := len V) (by simp [len,V]) (fun _ _ => rfl) (fun _ _ => rfl)
  have post := (Net.Rep.refl final).snd.compute V (k+1)
  exact Executes.seq (pre.weaken (by omega))
    (Executes.seq he (Executes.seq main post.executes))

def Net.best (u v : Net A (H × ℝ)) : Net A (H × ℝ) :=
  (u.snd.lt v.snd).cond v u

theorem Net.Rep.best {u v : Net A (H × ℝ)} {f g : X → H × ℝ}
    (hf : u.Rep a f) (hg : v.Rep a g) :
    (u.best v).Rep a (fun x => PlaneCut.best (f x) (g x)) :=
  (hf.snd.lt hg.snd).cond hg hf

def Cmd.offers (first : Cmd Unit (H × ℝ)) (body : Cmd B (H × ℝ)) : Cmd Unit (H × ℝ) :=
  let i := Net.refl (Unit × (H × ℝ) × B)
  let j := Net.refl ((Unit × (H × ℝ) × B) × (H × ℝ))
  first.bind ((body.before i.snd.snd).after (j.fst.snd.fst.best j.snd)).iterate

def Cmd.filteredOffers (first : Cmd Unit (H × ℝ)) (test : Guard B)
    (body : Cmd B (H × ℝ)) : Cmd Unit (H × ℝ) :=
  let i := Net.refl (Unit × (H × ℝ) × B)
  let j := Net.refl ((Unit × (H × ℝ) × B) × (H × ℝ))
  let keep := j.fst.snd.fst
  let guard : Guard _ := ⟨test.code.plug j.fst.snd.snd.code⟩
  first.bind ((body.before i.snd.snd).after (guard.cond (keep.best j.snd) keep)).iterate

variable {z : X → H × ℝ} {offer : (x : X) → I x → H × ℝ}
  {firstCmd : Cmd Unit (H × ℝ)} {bodyCmd : Cmd B (H × ℝ)}

theorem offers (L : (x : X) → List (I x))
    (first : firstCmd.Rep (k+1) (blank X) (tape L b) z)
    (body : bodyCmd.Rep k (fun t : Σ x, I x => b t.1 t.2) (fun t => tape L b t.1)
      (fun t => offer t.1 t.2)) :
    (firstCmd.offers bodyCmd).Rep (k+1) (blank X) (tape L b)
      (fun x => Reduction.scan (z x) (L x) (offer x)) := by
  unfold Cmd.offers
  apply first.bind
  refine Build.iterate L (fun x r i => PlaneCut.best r (offer x i)) ?_
  let input := fun t : Σ x, (H × ℝ) × I x => ((),t.2.1,b t.1 t.2.2)
  let get := fun t : Σ x, (H × ℝ) × I x => (⟨t.1,t.2.2⟩ : Σ x, I x)
  have i := Net.Rep.refl input
  have j := Net.Rep.refl (fun t => (input t,offer t.1 t.2.2))
  exact ((body.pull get).before i.snd.snd).after (j.fst.snd.fst.best j.snd)

theorem filtered_offers {test : Guard B} (L : (x : X) → List (I x))
    (p : (x : X) → I x → Prop) [∀ x, DecidablePred (p x)]
    (hp : test.Rep (fun t : Σ x, I x => b t.1 t.2) (fun t => p t.1 t.2))
    (first : firstCmd.Rep (k+1) (blank X) (tape L b) z)
    (body : bodyCmd.Rep k (fun t : Σ x, I x => b t.1 t.2) (fun t => tape L b t.1)
      (fun t => offer t.1 t.2)) :
    (firstCmd.filteredOffers test bodyCmd).Rep (k+1) (blank X) (tape L b)
      (fun x => Reduction.scan (z x) ((L x).filter (fun i => decide (p x i))) (offer x)) := by
  unfold Cmd.filteredOffers
  apply first.bind
  refine (Build.iterate (b := b) (k := k) L
    (fun x r i => if p x i then PlaneCut.best r (offer x i) else r) ?_).congr
      (fun x => Driver.filter_scan (L x) (p x) (z x) (offer x))
  let input := fun t : Σ x, (H × ℝ) × I x => ((),t.2.1,b t.1 t.2.2)
  let get := fun t : Σ x, (H × ℝ) × I x => (⟨t.1,t.2.2⟩ : Σ x, I x)
  have i := Net.Rep.refl input
  have j := Net.Rep.refl (fun t => (input t,offer t.1 t.2.2))
  have keep := j.fst.snd.fst
  have ht : (⟨test.code.plug (Net.refl _).fst.snd.snd.code⟩ :
      Guard ((Unit × (H × ℝ) × B) × (H × ℝ))).Rep
      (fun t => (input t,offer t.1 t.2.2)) (fun t => p t.1 t.2.2) := by
    intro t
    change 1 ≤ (test.code.plug _).val _ ↔ _
    rw [Expr.val_plug]
    exact (congrArg (fun r => 1 ≤ test.code.val r)
      (funext fun l => j.fst.snd.snd l t)).to_iff.trans (hp (get t))
  exact ((body.pull get).before i.snd.snd).after (ht.cond (keep.best j.snd) keep)

end Lumii.Driver.Build
