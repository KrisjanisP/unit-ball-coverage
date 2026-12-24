import Lumii.Driver.Cycle
import Lumii.Driver.Tape
import Lumii.Driver.Arithmetic
import Lumii.Reduction.Search

/-!
Fold over the row labels. The body of each iteration can scan the whole
tape and run nested folds. It receives the current row on the operand
stack. Only one suspended copy of the input is needed at each level.
-/

open Lumii.PlaneCut Lumii.PlaneCut.Ram Lumii.Reduction

namespace Lumii.Driver
noncomputable section
variable {X A B H : Type} [Pack A] [Pack B] [Pack H]
  {I : X → Type} {a : X → A} {b : (x : X) → I x → B}
  {h : X → H} {k : ℕ}

theorem iterateWith {T S : ℕ → ℕ} (ht : ∀ i, 0 < T i)
    (L : (x : X) → List (I x)) (step : (x : X) → H → I x → H)
    (hc : Evaluates T S (fun t : Σ x, H × I x => (a t.1,t.2.1,b t.1 t.2.2))
      (fun t => tape L b t.1) (fun t => step t.1 t.2.1 t.2.2)) :
    Evaluates (fun i => T i * (i+1)) S (fun x => (a x,h x)) (tape L b)
      (fun x => (L x).foldl (step x) (h x)) := by
  let V := tape L b
  let init x := (a x,h x)
  let final x := (a x,(L x).foldl (step x) (h x))
  have pre := backup (a := init) (b := b) (c := b) L
    (Circuit.refl (fun t : Σ x, I x => (init t.1,b t.1 t.2))).snd
  have i := Circuit.refl (fun x => ((V x).length : ℝ))
  have dup := (header (i.pair i) V 1).spare
    (fun x => words (init x) ++ rows (V x)) (width (A × H) + width B) (by
      intro x
      simp only [List.length_append,words_length,rows_length,len,Nat.add_mul,Nat.mul_succ]
      omega)
  have main := cycleWith ht L a b h step hc
  have post := (Circuit.refl final).snd.compute V 1
  have he : Flow 1 (len V) (saved init V V)
      (fun x s => Part.counted (L x).length (frame (init x) (V x) (rows (V x) ++ s))) := by
    refine dup.congr (fun _ => rfl) ?_ ?_ <;> intros <;>
      simp [init,saved,frame,Part.counted,V]
  have ht' : ∀ i, i+1 ≤ T i * (i+1) := fun i => Nat.le_mul_of_pos_left _ (ht i)
  exact ((pre.seq he).linear S ht').seq ((main.congr (by simp [len])
    (fun _ _ => rfl) (fun _ _ => rfl)).seq (Flow.linear post S ht'))

theorem iterate (L : (x : X) → List (I x)) (step : (x : X) → H → I x → H)
    (hc : Computes k (fun t : Σ x, H × I x => (a t.1,t.2.1,b t.1 t.2.2))
      (fun t => tape L b t.1) (fun t => step t.1 t.2.1 t.2.2)) :
    Computes (k+1) (fun x => (a x,h x)) (tape L b) (fun x => (L x).foldl (step x) (h x)) := by
  apply Timed.power
  simp only [pow_succ]
  exact iterateWith (T := fun i => (i+1)^k) (fun i => by positivity) L step
    (Flow.timed hc _ (fun _ => le_rfl))

theorem Circuit.best {f g : X → H × ℝ} (hf : Circuit a f) (hg : Circuit a g) :
    Circuit a (fun x => PlaneCut.best (f x) (g x)) :=
  (hf.snd.lt hg.snd).cond hg hf

variable {z : X → H × ℝ} {offer : (x : X) → I x → H × ℝ}

theorem offersWith {T S : ℕ → ℕ} (ht : ∀ i, 0 < T i) (L : (x : X) → List (I x))
    (first : Evaluates (fun i => T i * (i+1)) S (blank X) (tape L b) z)
    (body : Evaluates T S (fun t : Σ x, I x => b t.1 t.2) (fun t => tape L b t.1)
      (fun t => offer t.1 t.2)) :
    Evaluates (fun i => T i * (i+1)) S (blank X) (tape L b)
      (fun x => scan (z x) (L x) (offer x)) := by
  apply (first.keep (fun i => Nat.mul_pos (ht i) (Nat.succ_pos _))).seq
  refine iterateWith ht L (fun x r i => best r (offer x i)) ?_
  let input := fun t : Σ x, (H × ℝ) × I x => ((),t.2.1,b t.1 t.2.2)
  have i := Circuit.refl input
  have sub := (body.pull (fun t : Σ x, (H × ℝ) × I x => ⟨t.1,t.2.2⟩)).before i.snd.snd ht
  have j := Circuit.refl (fun t => (input t,offer t.1 t.2.2))
  exact sub.after (j.fst.snd.fst.best j.snd) ht

theorem offers (L : (x : X) → List (I x))
    (first : Computes (k+1) (blank X) (tape L b) z)
    (body : Computes k (fun t : Σ x, I x => b t.1 t.2) (fun t => tape L b t.1)
      (fun t => offer t.1 t.2)) :
    Computes (k+1) (blank X) (tape L b) (fun x => scan (z x) (L x) (offer x)) := by
  apply Timed.power
  simp only [pow_succ]
  exact offersWith (T := fun i => (i+1)^k) (b := b) (offer := offer) (fun i => by positivity) L
    (Flow.timed first _ (fun i => by rw [pow_succ])) (Flow.timed body _ (fun _ => le_rfl))

omit [Pack H] in
theorem filter_scan {J : Type} (L : List J) (p : J → Prop) [DecidablePred p]
    (z : H × ℝ) (f : J → H × ℝ) :
    L.foldl (fun u i => if p i then best u (f i) else u) z =
      scan z (L.filter (fun i => decide (p i))) f := by
  induction L generalizing z with
  | nil => rfl
  | cons i l ih =>
    by_cases h : p i <;> simp only [List.foldl_cons, List.filter_cons, h, ↓reduceIte,
      decide_true, decide_false, Bool.false_eq_true] <;> exact ih _

theorem filtered_offers (L : (x : X) → List (I x)) (p : (x : X) → I x → Prop)
    [∀ x, DecidablePred (p x)] (hp : Test (fun t : Σ x, I x => b t.1 t.2) (fun t => p t.1 t.2))
    (first : Computes (k+1) (blank X) (tape L b) z)
    (body : Computes k (fun t : Σ x, I x => b t.1 t.2) (fun t => tape L b t.1)
      (fun t => offer t.1 t.2)) :
    Computes (k+1) (blank X) (tape L b)
      (fun x => scan (z x) ((L x).filter (fun i => decide (p x i))) (offer x)) := by
  apply first.bind
  refine (iterate (a := blank X) (b := b) (h := z) (k := k) L
    (fun x r i => if p x i then best r (offer x i) else r) ?_).congr
      (fun x => filter_scan (L x) (p x) (z x) (offer x))
  let input := fun t : Σ x, (H × ℝ) × I x => ((),t.2.1,b t.1 t.2.2)
  have i := Circuit.refl input
  let get := fun t : Σ x, (H × ℝ) × I x => (⟨t.1,t.2.2⟩ : Σ x, I x)
  have sub := (body.pull get).before i.snd.snd
  have j := Circuit.refl (fun t => (input t,offer t.1 t.2.2))
  have ht := (j.fst.snd.snd.trans (hp.pull get).decide).isTrue
  apply sub.after
  exact (ht.congr (fun _ => decide_eq_true_iff)).cond
    (j.fst.snd.fst.best j.snd) j.fst.snd.fst

end
end Lumii.Driver
