import Lumii.PlaneCut.Ram.Unroll.Contact
import Lumii.PlaneCut.Wall.Stop

/-!
Unroll the tokens, marked incidences and columns of a stopped-wall drawing.
The open-band test selects pairs, not individual roots. Tips and contacts
with either parent side also enter the final mark test without clipping.
-/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut.Ram.Unroll
namespace Frame

variable {n : ℕ} {f : Frame n} {v : Fin n → ℝ} {c : Trapezoid}
  {A : Batch n (Site n)} {H : Finset Key}

private theorem rep_insert {α β : Type} [DecidableEq β] {B : Batch n α}
    {d : α → β} {S : Finset β} (a : α) (h : B.Rep v d S) :
    ((Batch.single a).union B).Rep v d (insert (d a) S) := by
  simpa only [Finset.singleton_union] using (Batch.rep_single a v d).union h

private def bits : Batch n Bool := Batch.plain [true, false]

private theorem rep_bits (v : Fin n → ℝ) : bits.Rep v id Finset.univ := by
  have he : ([true, false].map id).toFinset = Finset.univ := by
    ext b
    cases b <;> simp
  rw [← he]
  exact Batch.rep_plain _ _ _

def tokens (f : Frame n) (A : Batch n (Site n)) : Batch n (Bound n) :=
  (Batch.single f.bottom).union ((Batch.single f.top).union
    ((A.product bits).image fun t => Bound.arc t.1 t.2))

theorem Rep.tokens (h : f.Rep v c) (ha : A.Rep v (fun k => k.val v) H) :
    (f.tokens A).Rep v (fun t => t.val v) (Wall.tokens c H) := by
  classical
  rw [Frame.tokens, Wall.tokens, ← h.bottom, ← h.top]
  refine rep_insert _ (rep_insert _ ?_)
  exact (ha.product (rep_bits v)).image fun _ => rfl

private def tipMarks (k : Site n) : Batch n (Bound n × Expr n) :=
  let xs := Batch.plain [k.x.add k.r.root, k.x.sub k.r.root]
  (bits.product xs).image fun z => (Bound.arc k z.1, z.2)

open scoped Classical in
private noncomputable def tipSet (k : Key) : Finset (Side × ℝ) :=
  ((Finset.univ : Finset Bool) ×ˢ {k.1 0 + Real.sqrt k.2, k.1 0 - Real.sqrt k.2}).image
    fun z => (Side.arc k z.1, z.2)

private theorem rep_tipMarks (k : Site n) (v : Fin n → ℝ) :
    (tipMarks k).Rep v (Prod.map (fun t => t.val v) (fun x => x.val v)) (tipSet (k.val v)) := by
  classical
  have hx : (Batch.plain [k.x.add k.r.root, k.x.sub k.r.root]).Rep v (fun x => x.val v)
      {(k.val v).1 0 + Real.sqrt (k.val v).2, (k.val v).1 0 - Real.sqrt (k.val v).2} := by
    simpa [Site.val, point, Expr.val] using
      Batch.rep_plain [k.x.add k.r.root, k.x.sub k.r.root] v (fun x => x.val v)
  unfold tipMarks tipSet
  exact ((rep_bits v).product hx).image fun _ => rfl

/-- The branch is a literal bit in the syntax. At equality the lower arc wins. -/
private def contactMark (k : Site n) (p : XY n) : Batch n (Bound n × Expr n) :=
  let upper := k.y.strict p.2
  ⟨[(upper, .arc k true, p.1), (notE upper, .arc k false, p.1)]⟩

private noncomputable def hit (k : Key) (p : Plane) : Side × ℝ :=
  (Side.arc k (decide (k.1 1 < p 1)), p 0)

open scoped Classical in
private theorem rep_hits (k : Site n) {P : Batch n (XY n)} {V : Finset Plane}
    (hp : P.Rep v (pos v) V) :
    (P.biUnion (contactMark k)).Rep v (Prod.map (fun t => t.val v) (fun x => x.val v))
      (V.image (hit (k.val v))) := by
  rw [← Finset.biUnion_singleton]
  apply hp.biUnion
  intro p z
  by_cases hu : k.y.val v < p.2.val v <;>
    simp [contactMark, hit, Bound.val, Site.val, pos, point, hu, eq_comm]

private def rawMarks (f : Frame n) (A : Batch n (Site n)) : Batch n (Bound n × Expr n) :=
  (A.biUnion fun k => (tipMarks k).union
    (((sidePoints k f.bottom).biUnion (contactMark k)).union
      ((sidePoints k f.top).biUnion (contactMark k)))).union
  (((A.product A).filter (fun z => f.meets z.1 z.2)).biUnion fun z =>
    (contacts z.1 z.2).biUnion (contactMark z.1))

open scoped Classical in
private theorem Rep.rawMarks (h : f.Rep v c) (ha : A.Rep v (fun k => k.val v) H) :
    (f.rawMarks A).Rep v (Prod.map (fun t => t.val v) (fun x => x.val v))
      ((H.biUnion fun k => tipSet k ∪
        ((Wall.sidePoints k c.bottom).image (hit k) ∪
          (Wall.sidePoints k c.top).image (hit k))) ∪
        (((H ×ˢ H).filter (fun z => finiteMeet c.band.region z.1 z.2)).biUnion fun z =>
          (pairPoints z.1 z.2).image (hit z.1))) := by
  unfold Frame.rawMarks
  refine Batch.Rep.union (ha.biUnion ?_) ?_
  · intro k
    rw [← h.bottom, ← h.top]
    exact (rep_tipMarks k v).union ((rep_hits k (rep_sidePoints k f.bottom v)).union
      (rep_hits k (rep_sidePoints k f.top v)))
  · refine Batch.Rep.biUnion ((ha.product ha).filter ?_) ?_
    · exact fun z => h.meets z.1 z.2
    · exact fun z => rep_hits z.1 (rep_contacts z.1 z.2 v)

def marks (f : Frame n) (A : Batch n (Site n)) : Batch n (Bound n × Expr n) :=
  (f.rawMarks A).filter fun z =>
    let r := z.1.rad z.2
    (eqE r .zero).either ((Expr.zero.strict r).both ((f.tokens A).ex fun t =>
      (Expr.zero.weak (t.rad z.2)).both ((notE (z.1.eqE t)).both
        (eqE (z.1.height z.2) (t.height z.2)))))

theorem Rep.marks (h : f.Rep v c) (ha : A.Rep v (fun k => k.val v) H) :
    (f.marks A).Rep v (Prod.map (fun t => t.val v) (fun x => x.val v)) (Wall.marks c H) := by
  classical
  rw [Frame.marks, Wall.marks]
  refine (h.rawMarks ha).filter ?_
  intro z
  simp only [Expr.yes_either, yes_eqE, Expr.yes_both, Expr.yes_strict, Bound.val_rad,
    Expr.val, Prod.map_fst, Prod.map_snd]
  refine or_congr Iff.rfl (and_congr_right' ((h.tokens ha).ex ?_))
  intro t
  simp [Expr.val, ne_eq]

def columns (f : Frame n) (A : Batch n (Site n)) : Batch n (Expr n) :=
  (Batch.single f.lo).union ((Batch.single f.hi).union ((f.marks A).image Prod.snd))

theorem Rep.columns (h : f.Rep v c) (ha : A.Rep v (fun k => k.val v) H) :
    (f.columns A).Rep v (fun x => x.val v) (Wall.columns c H) := by
  classical
  rw [Frame.columns, Wall.columns, ← h.lo, ← h.hi]
  refine rep_insert _ (rep_insert _ ?_)
  exact (h.marks ha).image fun _ => rfl

end Frame
end Lumii.PlaneCut.Ram.Unroll
