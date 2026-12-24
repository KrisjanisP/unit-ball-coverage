import Lumii.Driver.TangentCircuit
import Lumii.Driver.GapRam
import Lumii.Driver.Interface
import Lumii.OneCall.Transfer

/-! Prepare the doubled tangent query and retain the pole for decoding. -/

open Lumii.SphereChart Lumii.CapTransfer Lumii.SphereDepth Lumii.PlaneCut
open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver
noncomputable section

def tipScale {n : ℕ} (a : Fin n → Space) (b : Fin n → ℝ) :=
  Tangent.scale (OneCall.rotated a b) b (List.finRange n)

def queryRows {n : ℕ} (a : Fin n → Space) (b w : Fin n → ℝ) :=
  (List.finRange n).flatMap (fun i =>
    [tangentRow (OneCall.rotated a b) b w (tipScale a b) (i,false),
     tangentRow (OneCall.rotated a b) b w (tipScale a b) (i,true)])

def queryHeader {n : ℕ} (a : Fin n → Space) (b w : Fin n → ℝ) :=
  (tangentHeader (OneCall.rotated a b) b w (tipScale a b),chosenPole a b)

private theorem scale_flow {X : Type} {n : X → ℕ} (u : (x : X) → Fin (n x) → Space)
    (b w : (x : X) → Fin (n x) → ℝ) :
    SortedFlow n (layout (blank X) (tape (order n) (capRows u b w)))
      (layout (fun x => Tangent.scale (u x) (b x) (order n x))
        (tape (order n) (capRows u b w))) := by
  let B := capRows u b w
  let L := tape (order n) B
  let coord := fun (j : Fin 2) x i => Tangent.slot (u x) (b x) i j
  let gap := fun j x => Tangent.gap (tape (order n) (coord j) x)
  have pass {A : Type} [Pack A] (a : X → A) (j : Fin 2) :
      SortedFlow (len L) (layout a L) (layout (fun x => (a x,gap j x)) L) := by
    let view := fun t : Σ x, Fin (n x) => (a t.1,B t.1 t.2)
    have i := (Circuit.refl view).snd
    have p : Circuit view (fun t => Tangent.slot (u t.1) (b t.1) t.2) :=
      Circuit.tangentSlot (I := fun t : Σ x, Fin (n x) => Fin (n t.1))
        (a := fun t => u t.1) (b := fun t => b t.1) (i := Sigma.snd) i.fst i.snd.fst
    exact sortedGap (a := a) (b := B) (f := coord j) (order n) (p.coord j)
  let first := fun x => ((),gap 0 x)
  let both := fun x => (first x,gap 1 x)
  have i := Circuit.refl both
  have lo := ((i.fst.snd.le i.snd).cond i.fst.snd i.snd).congr
    (fun _ => (min_def _ _).symm)
  have five : Circuit both (fun _ => (5 : ℝ)) :=
    (Circuit.natConst both 5).congr fun _ => by norm_num
  have r : Circuit both (fun x => Tangent.scale (u x) (b x) (order n x)) := by
    apply (lo.div five).congr
    intro x
    simp only [both,first,gap,tape,coord,Tangent.scale,Tangent.radius,List.map_map,
      Function.comp_def]
  have h := (pass (blank X) 0).seq ((pass first 1).seq (Flow.sorted (r.compute L 1)))
  exact h.congr (by simp [len,L,order]) (fun _ _ => rfl) (fun _ _ => rfl)

private theorem rows_pairs {I A : Type} [Pack A] (L : List I) (f : I → Bool → A) :
    rows (L.map (fun i => (f i false,f i true))) =
      rows (L.flatMap (fun i => [f i false,f i true])) := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    change words (f i false,f i true) ++ rows (l.map _) =
      words (f i false) ++ (words (f i true) ++ rows (l.flatMap _))
    rw [words_prod,List.append_assoc,ih]

-- Each pair occupies one record during conversion. Drop the record count,
-- leaving the very same tape as two individual rows per label.
private theorem tangent_output {X : Type} {n : X → ℕ} (u : (x : X) → Fin (n x) → Space)
    (b w : (x : X) → Fin (n x) → ℝ) (r : X → ℝ) :
    Flow 1 n (layout r (tape (order n) (capRows u b w)))
      (fun x s => ⟨words (tangentHeader (u x) (b x) (w x) (r x)) ++ s,
        rows ((order n x).flatMap (fun i =>
          [tangentRow (u x) (b x) (w x) (r x) (i,false),
           tangentRow (u x) (b x) (w x) (r x) (i,true)])),[],[]⟩) := by
  let H := fun x => tangentHeader (u x) (b x) (w x) (r x)
  let f := fun x i k => tangentRow (u x) (b x) (w x) (r x) (i,k)
  let P := fun x i => (f x i false,f x i true)
  let T := tape (order n) P
  have prep := tangent_header (order n) (order_all n) u b w r
  have write := convert (a := H) (b := capRows u b w) (c := P)
    ((tangent_row u b w r false).pair (tangent_row u b w r true))
  have i := Circuit.refl (fun x => ((len T x : ℝ),H x))
  have drop := header i.snd T 1
  refine Flow.seq ?_ (write.seq ?_)
  · exact Flow.congr prep (by simp [len,order]) (fun _ _ => rfl) (fun _ _ => rfl)
  · refine drop.congr (by simp [len,T,order]) ?_ ?_
    · intros
      simp only [layout,frame,T,len,words_prod,words_real,List.cons_append,List.nil_append]
    · intro x s
      exact congrArg (fun t => (⟨words (H x) ++ s,t,[],[]⟩ : Stacks))
        (rows_pairs (order n x) (f x))

theorem query_flow {X : Type} {n : X → ℕ} (u : (x : X) → Fin (n x) → Space)
    (b w : (x : X) → Fin (n x) → ℝ) :
    SortedFlow n (layout (blank X) (tape (order n) (capRows u b w)))
      (fun x s => ⟨words (queryHeader (u x) (b x) (w x)) ++ s,
        rows (queryRows (u x) (b x) (w x)),[],[]⟩) := by
  let q := fun x => chosenPole (u x) (b x)
  let U := fun x => OneCall.rotated (u x) (b x)
  let view := fun t : Σ x, Fin (n x) => (q t.1,capRows u b w t.1 t.2)
  have i := Circuit.refl view
  have rotate := convert (a := q) (b := capRows u b w) (c := capRows U b w)
    (((i.fst.vsub (Circuit.north view)).reflect i.snd.fst).pair i.snd.snd)
  have start := pole (order n) (order_all n) u b w
  have rest := (scale_flow U b w).seq
    (tangent_output U b w (fun x => tipScale (u x) (b x))).sorted
  have save := rest.spare (fun x => words (q x)) (width Space) (by
    intro x
    rw [words_length]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine SortedFlow.seq ?_ (rotate.sorted.seq ?_)
  · exact (Flow.sorted start).congr (by simp [len,order]) (fun _ _ => rfl) (fun _ _ => rfl)
  · refine save.congr (fun _ => rfl) (fun _ _ => rfl) ?_
    intro x s
    simp only [queryHeader,words_prod,List.append_assoc]
    rfl

end
end Lumii.Driver
