import Lumii.Tangent.GapScan
import Lumii.Driver.Tape
import Lumii.Driver.Vectors
import Lumii.PlaneCut.Ram.TapeSort

/-!
Compute the spacing bound while retaining the caller's header and original
row order. Only the six-word coordinate tape is sorted.
-/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite Lumii.Reduction

namespace Lumii.Driver
noncomputable section

/-- The clock for a bounded number of sorts and linear passes. -/
def sortCost (n : ℕ) := (n+1)*(Nat.clog 2 n+1)

def SortedFlow {X : Type} (n : X → ℕ) (u v : Layout X) : Prop :=
  ∃ (p : Part) (c : ℕ), ∀ (x : X) (s : List ℝ),
    p.Runs (u x s) (v x s) (c * sortCost (n x)) (c * (n x + 1) + s.length)

variable {X : Type} {n : X → ℕ} {u v w : Layout X}

namespace SortedFlow

theorem seq (h : SortedFlow n u v) (g : SortedFlow n v w) : SortedFlow n u w := by
  obtain ⟨p,c,hp⟩ := h
  obtain ⟨q,d,hq⟩ := g
  refine ⟨p.seq q,c+d,fun x s => ((hp x s).join (hq x s)).mono ?_ ?_⟩
  · rw [Nat.add_mul]
  · rw [Nat.add_mul]
    omega

theorem congr (h : SortedFlow n u v) {m : X → ℕ} {u' v' : Layout X}
    (hn : ∀ x, n x = m x) (hu : ∀ x s, u x s = u' x s) (hv : ∀ x s, v x s = v' x s) :
    SortedFlow m u' v' := by
  rwa [← funext hn, ← funext (fun x => funext (hu x)), ← funext (fun x => funext (hv x))]

theorem spare (h : SortedFlow n u v) (r : X → List ℝ) (c : ℕ)
    (hr : ∀ x, (r x).length ≤ c * (n x + 1)) :
    SortedFlow n (fun x s => u x (r x ++ s)) (fun x s => v x (r x ++ s)) := by
  obtain ⟨p,d,hp⟩ := h
  refine ⟨p,d+c,fun x s => (hp x (r x ++ s)).mono ?_ ?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · rw [Nat.add_mul, List.length_append]
    have := hr x
    omega

end SortedFlow

theorem Flow.sorted (h : Flow 1 n u v) : SortedFlow n u v := by
  obtain ⟨p,c,hp⟩ := h
  refine ⟨p,c,fun x s => (hp x s).mono (Nat.mul_le_mul_left _ ?_) le_rfl⟩
  rw [pow_one]
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

private def pad (r : ℝ) := (r, (0 : Vec 5))

private def scalar6 (r : ℝ) : Fin 6 → ℝ := fields (pad r)

private def ordered (xs : X → List ℝ) (x : X) :=
  (xs x).mergeSort (fun a b => decide (a ≤ b))

private theorem scalarCmp :
    TapeSort.Computes TapeSort.eventCmp scalar6 (fun a b => decide (a ≤ b)) := by
  intro x y
  simp only [TapeSort.eventCmp, Expr.yes_weak, Expr.val, decide_eq_true_eq]
  rfl

private theorem scalarRows (xs : List ℝ) : flatten scalar6 xs = rows (xs.map pad) := by
  rw [rows, List.flatMap_map]
  rfl

private theorem sortScalars {A : Type} [Pack A] (a : X → A) (xs : X → List ℝ) :
    SortedFlow (len xs) (layout a (tape xs (fun _ => pad)))
      (layout a (tape (ordered xs) (fun _ => pad))) := by
  let view := fun x => (((xs x).length : ℝ),a x)
  have i := Circuit.refl view
  have prep := header (i.fst.pair ((Circuit.zero view).pair i)) (tape xs (fun _ => pad)) 1
  refine SortedFlow.seq (v := fun x s =>
    ⟨((xs x).length:ℝ) :: 0 :: ((xs x).length:ℝ) :: (words (a x) ++ s),
      rows ((xs x).map pad),[],[]⟩) ?_ ?_
  · refine prep.sorted.congr (by simp [len]) ?_ ?_
    · intros; simp [layout,frame,view]
    · intros; simp [view,tape]
  let p := TapeSort.part TapeSort.eventCmp
  refine ⟨p,p.size*20+(28+width A+p.size),fun x s => ?_⟩
  have h := TapeSort.sort_run scalarCmp (xs x)
    (((xs x).length:ℝ) :: (words (a x) ++ s)) [] [] []
  simp only [TapeSort.stack,scalarRows,List.append_nil,List.length_cons,
    List.length_append,words_length,List.length_nil,Nat.add_zero] at h
  simp only [layout,frame,tape,List.length_map,ordered,List.length_mergeSort,len]
  refine h.mono ?_ ?_
  · have hb : TapeSort.bill (xs x).length + 1 ≤ 20 * sortCost (xs x).length := by
      unfold TapeSort.bill sortCost
      nlinarith
    refine (Nat.mul_le_mul_left p.size hb).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · rw [Nat.mul_succ]
    simp only [Nat.add_mul]
    unfold p
    omega

private theorem scanScalars {A : Type} [Pack A] (a : X → A) (xs : X → List ℝ) :
    Computes 1 a (tape (ordered xs) (fun _ => pad))
      (fun x => (a x,Tangent.gap (xs x))) := by
  have h := accumulate (b := fun _ => pad) (ordered xs) (fun _ => Tangent.step)
    ((Circuit.zero a).pair (Circuit.one a)) (by
      let view := fun t : Σ _ : X, (ℝ × ℝ) × ℝ => (a t.1,t.2.1,pad t.2.2)
      have i := Circuit.refl view
      have prev := i.snd.fst.fst
      have bound := i.snd.fst.snd
      have curr := i.snd.snd.fst
      have diff := curr.sub prev
      have low := ((bound.le diff).cond bound diff).congr
        (fun _ => (min_def _ _).symm)
      exact curr.pair ((prev.lt curr).cond low bound))
  have i := Circuit.refl (fun x => (a x,(ordered xs x).foldl Tangent.step (0,1)))
  exact h.after (i.fst.pair i.snd.snd)

-- Recovery only pairs positions. The saved rows need not be in sorted order.
private theorem recoverEqual {A B C : Type} [Pack A] [Pack B] [Pack C]
    (a : X → A) (bs : X → List B) (cs : X → List C)
    (he : ∀ x, (bs x).length = (cs x).length) :
    Flow 1 (len bs) (saved a cs bs) (layout a bs) := by
  let L := fun x => (bs x).zip (cs x)
  have hb : tape L (fun _ => Prod.fst) = bs := funext fun x => List.map_fst_zip (he x).le
  have hc : tape L (fun _ => Prod.snd) = cs := funext fun x => List.map_snd_zip (he x).ge
  have h := recover L a (fun _ => Prod.fst) (fun _ => Prod.snd)
  rwa [hb,hc] at h

theorem sortedGap {X A B : Type} [Pack A] [Pack B] {I : X → Type} {a : X → A}
    {b : (x : X) → I x → B} {f : (x : X) → I x → ℝ} (L : (x : X) → List (I x))
    (hc : Circuit (fun t : Σ x, I x => (a t.1,b t.1 t.2)) (fun t => f t.1 t.2)) :
    SortedFlow (len (tape L b)) (layout a (tape L b))
      (layout (fun x => (a x,Tangent.gap (tape L f x))) (tape L b)) := by
  let xs := tape L f
  let orig := tape L b
  let out := fun x => (a x,Tangent.gap (xs x))
  let work := tape (ordered xs) (fun _ => pad)
  have start := backup (a := a) (b := b) (c := fun x i => pad (f x i)) L
    (hc.pair (Circuit.vzero _ 5))
  have mid : SortedFlow (len xs) (layout a (tape xs (fun _ => pad))) (layout out work) := by
    refine (sortScalars a xs).seq ?_
    exact (Flow.sorted (scanScalars a xs)).congr (by simp [len,ordered])
      (fun _ _ => rfl) (fun _ _ => rfl)
  have call := mid.spare (fun x => rows (orig x)) (width B) (by
    intro x
    simp only [orig,xs,rows_length,len,tape_length,Nat.mul_succ]
    omega)
  have stop := recoverEqual out orig work (by simp [orig,work,xs,ordered])
  refine start.sorted.seq (SortedFlow.seq ?_ stop.sorted)
  refine call.congr (by simp [len,xs]) ?_ (fun _ _ => rfl)
  intros
  simp [layout,saved,tape,xs,orig,Function.comp_def]

end
end Lumii.Driver
