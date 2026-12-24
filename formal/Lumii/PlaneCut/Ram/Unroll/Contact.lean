import Lumii.PlaneCut.Ram.Unroll.Words
import Lumii.PlaneCut.Ram.Unroll.Batch
import Lumii.PlaneCut.Ram.Leaf.Slots
import Lumii.PlaneCut.Wall.SideContacts

/-!
Guarded contact points for a pair of sites and for a site against a side.
The open-band test is separate from the guards for the two circle roots.
-/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut.Ram.Unroll

variable {n : ℕ}

abbrev XY (n : ℕ) := Expr n × Expr n

noncomputable def pos (v : Fin n → ℝ) (p : XY n) : Plane :=
  point (p.1.val v) (p.2.val v)

private def wire (a : Site n) : Leaf.Wire n := ![a.x, a.y, a.r, .zero, .zero]

def contacts (a b : Site n) : Batch n (XY n) :=
  ⟨(Leaf.contacts (wire a) (wire b)).map fun q => (q.valid, q.x, q.y)⟩

theorem rep_contacts (a b : Site n) (v : Fin n → ℝ) :
    (contacts a b).Rep v (pos v) (pairPoints (a.val v) (b.val v)) := by
  intro x
  change x ∈ pairPoints (Leaf.decode v (wire a)).key (Leaf.decode v (wire b)).key ↔ _
  rw [← Leaf.covers_contacts]
  constructor
  · rintro ⟨q, hq, hg, hx⟩
    exact ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, hg, hx.symm⟩
  · rintro ⟨z, hz, hg, hx⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
    exact ⟨q, hq, hg, hx.symm⟩

namespace Frame

variable {f : Frame n} {v : Fin n → ℝ} {c : Trapezoid}

def inside (f : Frame n) (p : XY n) : Expr n :=
  (f.lo.strict p.1).both ((p.1.strict f.hi).both
    (((f.bottom.height p.1).strict p.2).both (p.2.strict (f.top.height p.1))))

theorem Rep.inside (h : f.Rep v c) (p : XY n) :
    (f.inside p).yes v ↔ pos v p ∈ c.band.region := by
  simp [Frame.inside, h.lo, h.hi, h.bottom, h.top, Band.region, c.lower, c.upper, pos, point]

def meets (f : Frame n) (a b : Site n) : Expr n :=
  (notE (a.eqE b)).both ((contacts a b).ex f.inside)

theorem Rep.meets (h : f.Rep v c) (a b : Site n) :
    (f.meets a b).yes v ↔ finiteMeet c.band.region (a.val v) (b.val v) := by
  rw [Frame.meets, Expr.yes_both, yes_notE, Site.yes_eqE, finiteMeet]
  exact and_congr_right' ((rep_contacts a b v).ex (Q := fun x => x ∈ c.band.region) h.inside)

end Frame

/-- Like `Wall.sidePoints`, leave filtering against the actual side to the caller. -/
def sidePoints (a : Site n) (s : Bound n) : Batch n (XY n) :=
  match s with
  | .flat y =>
    let dx := (a.r.sub (y.sub a.y).sq).root
    Batch.plain [(a.x.add dx, y), (a.x.sub dx, y)]
  | .arc b _ => contacts a b

theorem rep_sidePoints (a : Site n) (s : Bound n) (v : Fin n → ℝ) :
    (sidePoints a s).Rep v (pos v) (Wall.sidePoints (a.val v) (s.val v)) := by
  classical
  cases s with
  | flat y =>
    let dx := (a.r.sub (y.sub a.y).sq).root
    simpa [sidePoints, dx, Wall.sidePoints, Bound.val, Site.val, pos, point, Expr.val,
      Expr.sq, pow_two] using
      Batch.rep_plain [(a.x.add dx, y), (a.x.sub dx, y)] v (pos v)
  | arc b _ => exact rep_contacts a b v

end Lumii.PlaneCut.Ram.Unroll
