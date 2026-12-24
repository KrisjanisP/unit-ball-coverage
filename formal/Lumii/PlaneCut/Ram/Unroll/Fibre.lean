import Lumii.PlaneCut.Ram.Unroll.Gap
import Lumii.PlaneCut.Ram.Unroll.Marks

/-!
Guarded searches on each column produce the blocked vertical gaps and their
ends. Marks and incident ends then determine the breaks in the arc domains.
-/

namespace Lumii.PlaneCut.Ram.Unroll
namespace Frame

variable {n : ℕ} {f : Frame n} {v : Fin n → ℝ} {c : Trapezoid}
  {A : Batch n (Site n)} {H : Finset Key}

private def inOpenE (a b x : Expr n) : Expr n := (a.strict x).both (x.strict b)

private theorem yes_inOpenE (a b x : Expr n) :
    (inOpenE a b x).yes v ↔ x.val v ∈ Set.Ioo (a.val v) (b.val v) := by
  simp only [inOpenE, Expr.yes_both, Expr.yes_strict, Set.mem_Ioo]

private def gaps (Y : Batch n (Expr n)) : Batch n (Expr n × Expr n) :=
  (Y.product Y).filter fun p =>
    (p.1.strict p.2).both (Y.all fun y => notE (inOpenE p.1 p.2 y))

private theorem rep_gaps {Y : Batch n (Expr n)} {S : Finset ℝ}
    (hy : Y.Rep v (fun y => y.val v) S) :
    (gaps Y).Rep v (Prod.map (fun y => y.val v) (fun y => y.val v)) (Wall.gaps S) := by
  classical
  rw [gaps, Wall.gaps]
  refine (hy.product hy).filter ?_
  intro p
  simp only [Expr.yes_both, Expr.yes_strict, Prod.map_fst, Prod.map_snd]
  exact and_congr_right' (hy.all fun y => by rw [yes_notE, yes_inOpenE])

private def pairMemE {α : Type} (B : Batch n (α × Expr n))
    (eqFirst : α → α → Expr n) (p : α × Expr n) : Expr n :=
  B.ex fun q => (eqFirst q.1 p.1).both (eqE q.2 p.2)

private theorem rep_pairMemE {α β : Type} {B : Batch n (α × Expr n)} {S : Finset (β × ℝ)}
    {d : α → β} {eqFirst : α → α → Expr n}
    (hb : B.Rep v (Prod.map d (fun x => x.val v)) S)
    (he : ∀ a b, (eqFirst a b).yes v ↔ d a = d b) (p : α × Expr n) :
    (pairMemE B eqFirst p).yes v ↔ Prod.map d (fun x => x.val v) p ∈ S := by
  rw [pairMemE, hb.ex (Q := fun q => q = Prod.map d (fun x => x.val v) p) (fun q => by
    simp only [Expr.yes_both, he, yes_eqE, Prod.ext_iff, Prod.map_fst, Prod.map_snd])]
  simp

def walls (f : Frame n) (A : Batch n (Site n)) : Batch n (Expr n × Expr n × Expr n) :=
  let B := f.tokens A
  ((f.columns A).filter (inOpenE f.lo f.hi)).biUnion fun x =>
    ((gaps (f.levels B x)).filter (f.blocked B x)).image (Prod.mk x)

theorem Rep.walls (h : f.Rep v c) (ha : A.Rep v (fun k => k.val v) H) :
    (f.walls A).Rep v (Prod.map (fun x => x.val v)
      (Prod.map (fun y => y.val v) (fun y => y.val v))) (Wall.walls c H) := by
  classical
  rw [Frame.walls, Wall.walls]
  refine ((h.columns ha).filter ?_).biUnion ?_
  · intro x
    rw [yes_inOpenE, h.lo, h.hi]
  · intro x
    exact ((rep_gaps (h.levels (h.tokens ha) x)).filter
      (h.blocked (h.tokens ha) x)).image (fun _ => rfl)

def ends (f : Frame n) (A : Batch n (Site n)) : Batch n (Expr n × Expr n) :=
  (f.walls A).biUnion fun w => Batch.plain [(w.1, w.2.1), (w.1, w.2.2)]

theorem Rep.ends (h : f.Rep v c) (ha : A.Rep v (fun k => k.val v) H) :
    (f.ends A).Rep v (Prod.map (fun x => x.val v) (fun y => y.val v)) (Wall.ends c H) := by
  classical
  rw [Frame.ends, Wall.ends]
  refine (h.walls ha).biUnion ?_
  intro w
  simpa using Batch.rep_plain [(w.1, w.2.1), (w.1, w.2.2)] v
    (Prod.map (fun x => x.val v) (fun y => y.val v))

def breaks (f : Frame n) (A : Batch n (Site n)) : Batch n (Bound n × Expr n) :=
  let B := f.tokens A
  (f.marks A).union <| (B.product (f.columns A)).filter fun z =>
    (Expr.zero.weak (z.1.rad z.2)).both <| (f.lone B z.2 z.1).both <|
    pairMemE (f.ends A) eqE (z.2, z.1.height z.2)

theorem Rep.breaks (h : f.Rep v c) (ha : A.Rep v (fun k => k.val v) H) :
    (f.breaks A).Rep v (Prod.map (fun s => s.val v) (fun x => x.val v)) (Wall.breaks c H) := by
  classical
  rw [Frame.breaks, Wall.breaks]
  refine (h.marks ha).union (((h.tokens ha).product (h.columns ha)).filter ?_)
  intro z
  simp only [Expr.yes_both, Expr.yes_weak, Expr.val, Bound.val_rad, h.lone (h.tokens ha),
    rep_pairMemE (h.ends ha) (fun a b => yes_eqE a b v), Prod.map, Bound.val_height]

def nodes (f : Frame n) (A : Batch n (Site n)) : Batch n (Expr n × Expr n) :=
  ((f.breaks A).filter fun z => f.inner (f.tokens A) z.1 z.2).image
    fun z => (z.2, z.1.height z.2)

theorem Rep.nodes (h : f.Rep v c) (ha : A.Rep v (fun k => k.val v) H) :
    (f.nodes A).Rep v (Prod.map (fun x => x.val v) (fun y => y.val v)) (Wall.nodes c H) := by
  classical
  rw [Frame.nodes, Wall.nodes]
  exact ((h.breaks ha).filter (fun z => h.inner (h.tokens ha) z.1 z.2)).image
    (fun z => Prod.ext rfl (Bound.val_height z.1 z.2 v))

def arcDomain (f : Frame n) (A : Batch n (Site n)) (s : Bound n) (x : Expr n) : Expr n :=
  (f.inner (f.tokens A) s x).both (notE (pairMemE (f.breaks A) Bound.eqE (s, x)))

theorem Rep.arcDomain (h : f.Rep v c) (ha : A.Rep v (fun k => k.val v) H)
    (s : Bound n) (x : Expr n) :
    (f.arcDomain A s x).yes v ↔ x.val v ∈ Wall.arcDomain c H (s.val v) := by
  simp only [Frame.arcDomain, Expr.yes_both, h.inner (h.tokens ha), yes_notE,
    rep_pairMemE (h.breaks ha) (fun a b => Bound.yes_eqE a b v), Prod.map,
    Wall.arcDomain, Set.mem_ofPred_eq]

end Frame
end Lumii.PlaneCut.Ram.Unroll
