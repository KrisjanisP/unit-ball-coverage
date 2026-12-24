import Lumii.PlaneCut.Ram.Leaf.Slots
import Lumii.PlaneCut.Ram.Leaf.Winner

/-!
Use a bounded comparison circuit rather than a sort in a leaf. A slot
qualifies only if it strictly improves the incumbent and beats every
valid slot in the score and coordinate order. All qualifying slots
then give the same answer, including at a simultaneous contact.
-/

open Lumii.SphereChart
namespace Lumii.PlaneCut.Ram.Leaf
noncomputable section
open Input Direct

structure Result (n : ℕ) where
  x : Expr n
  y : Expr n
  z : Expr n

variable {n : ℕ}

def Result.eval (a : Result n) (v : Fin n → ℝ) : Answer :=
  (point (a.x.val v) (a.y.val v),a.z.val v)

def same (x y : Expr n) := (x.weak y).both (y.weak x)

def lex (q t : Slot n) :=
  (q.x.strict t.x).either ((same q.x t.x).both (q.y.weak t.y))

def prefer (s : Slot n → Expr n) (q t : Slot n) :=
  ((s t).strict (s q)).either ((same (s t) (s q)).both (lex q t))

def check (s : Slot n → Expr n) (a : Result n) (L : List (Slot n)) (q : Slot n) :=
  q.valid.both ((a.z.strict (s q)).both
    (.strict (Expr.any L fun t => t.valid.both (.strict (prefer s q t) .one)) .one))

def pick (ok s : Slot n → Expr n) (a : Result n) : List (Slot n) → Result n
  | [] => a
  | q::L =>
    let tail := pick ok s a L
    ⟨.le .one (ok q) q.x tail.x,.le .one (ok q) q.y tail.y,.le .one (ok q) (s q) tail.z⟩

def circuit (W : List (Wire n)) (u : Fin 10 → Expr n) (b : Expr n) (a : Result n) :=
  let L := (raw W).map (gate u)
  let s := fun q => b.add (total W q)
  pick (check s a L) s a L

variable (v : Fin n → ℝ)

private theorem yes_same (x y : Expr n) : (same x y).yes v ↔ x.val v = y.val v := by
  simp only [same,Expr.yes_both,Expr.yes_weak,le_antisymm_iff.symm]

private theorem yes_lex (q t : Slot n) : (lex q t).yes v ↔
    Listing.pointTuple (q.pos v) ≤ Listing.pointTuple (t.pos v) := by
  simp only [lex,Expr.yes_either,Expr.yes_strict,Expr.yes_both,yes_same,Expr.yes_weak,
    Listing.pointTuple,Prod.Lex.toLex_le_toLex]
  rfl

private theorem yes_not (x : Expr n) : (x.strict .one).yes v ↔ ¬ x.yes v := by
  rw [Expr.yes_strict,Expr.yes,Expr.val,not_le]

theorem check_iff (s : Slot n → Expr n) (a : Result n) (L : List (Slot n))
    (S : Finset Plane) (pay : Plane → ℝ) (r : Answer)
    (hs : ∀ q, (s q).val v = pay (q.pos v)) (ha : a.eval v = r)
    (hc : ∀ x, Covers v x L ↔ x ∈ S) (q : Slot n) (hq : q ∈ L) :
    (check s a L q).yes v ↔ q.valid.yes v ∧ Wins S pay r (q.pos v) := by
  have hz : a.z.val v = r.2 := congrArg Prod.snd ha
  simp only [check,Expr.yes_both,yes_not,Expr.yes_any,prefer,Expr.yes_either,yes_same,yes_lex]
  simp only [Expr.yes_strict,hs,hz]
  constructor
  · rintro ⟨hv,hr,hn⟩
    refine ⟨hv,(hc _).mp ⟨q,hq,hv,rfl⟩,hr,?_⟩
    intro y hy
    obtain ⟨t,ht,htv,rfl⟩ := (hc y).mpr hy
    exact by_contra fun h => hn ⟨t,ht,htv,h⟩
  · rintro ⟨hv,_,hr,hbest⟩
    refine ⟨hv,hr,?_⟩
    rintro ⟨t,ht,htv,hn⟩
    exact hn (hbest _ ((hc _).mp ⟨t,ht,htv,rfl⟩))

private theorem pick_eq (ok s : Slot n → Expr n) (a : Result n) (L : List (Slot n))
    (z : Answer) (hn : (¬ ∃ q ∈ L, (ok q).yes v) → a.eval v = z)
    (hy : ∀ q ∈ L, (ok q).yes v → (q.pos v,(s q).val v) = z) :
    (pick ok s a L).eval v = z := by
  induction L with
  | nil => exact hn (by simp)
  | cons q L ih =>
    by_cases h : 1 ≤ (ok q).val v
    · simp only [pick,Result.eval,Expr.val,h,↓reduceIte]
      exact hy q List.mem_cons_self h
    · have ht := ih (fun hf => hn (by
        rintro ⟨x,hx,hv⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h hv
        · exact hf ⟨x,hx,hv⟩)) (fun t ht => hy t (List.mem_cons_of_mem _ ht))
      simp only [pick,Result.eval,Expr.val,h,↓reduceIte]
      exact ht

theorem circuit_eq (D : Block) (c : Cell) (b : ℝ) (r : Answer)
    (W : List (Wire n)) (u : Fin 10 → Expr n) (e : Expr n) (a : Result n)
    (hw : W.map (decode v) = D.data) (hu : ∀ i, (u i).val v = cellWords c i)
    (hb : e.val v = b) (ha : a.eval v = r) :
    (circuit W u e a).eval v = (D.leaf c.expand b r).1 := by
  let L := (raw W).map (gate u)
  let s := fun q => e.add (total W q)
  let S := leafPoints D.keys c.expand.band.region
  let pay := fun x => b+D.score x
  have hc (x : Plane) : Covers v x L ↔ x ∈ S := by
    classical
    unfold S
    rw [covers_gate v x c u hu,covers_raw v x D W hw,leafPoints,Finset.mem_filter]
  have hs (q : Slot n) : (s q).val v = pay (q.pos v) := by
    rw [Expr.val,hb,total_val v D W hw]
  have ht := check_iff v s a L S pay r hs ha hc
  have h := winner_eq D c.expand b r
  refine pick_eq v (check s a L) s a L _ ?_ ?_
  · intro hn
    rw [ha]
    apply Eq.symm
    apply h.1
    rintro ⟨x,hx⟩
    obtain ⟨q,hq,hv,rfl⟩ := (hc x).mpr hx.1
    exact hn ⟨q,hq,(ht _ hq).mpr ⟨hv,hx⟩⟩
  · intro q hq hq'
    rw [hs]
    exact (h.2 _ ((ht _ hq).mp hq').2).symm

end
end Lumii.PlaneCut.Ram.Leaf
