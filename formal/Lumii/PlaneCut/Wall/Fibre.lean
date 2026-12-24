import Lumii.PlaneCut.Wall.Stop
import Lumii.PlaneCut.Wall.Adjacent
import Lumii.PlaneCut.Wall.Emit

/-!
Group tied heights before making vertical edges. A gap is blocked when
no good pair of graphs bounds it on the column. Split an isolated arc
also at each incident wall stop, so every stop in the parent is a vertex.
-/

open Set Lumii.SphereChart

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical

def levels (c : Trapezoid) (H : Finset Key) (x : ℝ) : Finset ℝ :=
  ((tokens c H).filter (AtHeight c H x)).image (fun s => s.height x)

theorem level_iff {c : Trapezoid} {H : Finset Key} {x y : ℝ} :
    y ∈ levels c H x ↔ ∃ s, AtHeight c H x s ∧ s.height x = y := by
  simp only [levels, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨s,h,e⟩ => ⟨s,h.2,e⟩, fun ⟨s,h,e⟩ => ⟨s,⟨h.token,h⟩,e⟩⟩

def blocked (c : Trapezoid) (H : Finset Key) (x : ℝ) (p : ℝ × ℝ) : Prop :=
  ¬ ∃ g ∈ tokens c H ×ˢ tokens c H, Good c H g x ∧
    g.1.height x = p.1 ∧ g.2.height x = p.2

def walls (c : Trapezoid) (H : Finset Key) : Finset (Strip ℝ) :=
  ((columns c H).filter (· ∈ Ioo c.band.lo c.band.hi)).biUnion fun x =>
    ((gaps (levels c H x)).filter (blocked c H x)).image (Prod.mk x)

theorem wall_iff {c : Trapezoid} {H : Finset Key} {w : Strip ℝ} :
    w ∈ walls c H ↔ w.1 ∈ columns c H ∧ w.1 ∈ Ioo c.band.lo c.band.hi ∧
      w.2 ∈ gaps (levels c H w.1) ∧ blocked c H w.1 w.2 := by
  rcases w with ⟨x,p⟩
  simp [walls, and_assoc, -Prod.exists]

def ends (c : Trapezoid) (H : Finset Key) : Finset (ℝ × ℝ) :=
  (walls c H).biUnion fun w => {(w.1,w.2.1),(w.1,w.2.2)}

def breaks (c : Trapezoid) (H : Finset Key) : Finset (Side × ℝ) :=
  marks c H ∪ ((tokens c H ×ˢ columns c H).filter fun z =>
    0 ≤ rad z.1 z.2 ∧ lone c H z.2 z.1 ∧ (z.2,z.1.height z.2) ∈ ends c H)

def inside (c : Trapezoid) (H : Finset Key) (s : Side) (x : ℝ) : Prop :=
  s ∈ tokens c H ∧ x ∈ Ioo c.band.lo c.band.hi ∧ 0 ≤ rad s x ∧
    c.band.lower x < s.height x ∧ s.height x < c.band.upper x

def nodes (c : Trapezoid) (H : Finset Key) : Finset (ℝ × ℝ) :=
  ((breaks c H).filter fun z => inside c H z.1 z.2).image fun z => (z.2,z.1.height z.2)

def arcDomain (c : Trapezoid) (H : Finset Key) (s : Side) : Set ℝ :=
  {x | inside c H s x ∧ (s,x) ∉ breaks c H}

def arcs (c : Trapezoid) (H : Finset Key) : Finset (Strip Side) :=
  strips (tokens c H) (columns c H) (arcDomain c H)

def faces (c : Trapezoid) (H : Finset Key) : Finset (Strip Gap) :=
  strips (tokens c H ×ˢ tokens c H) (columns c H) (domain c H)

theorem inner_info {c : Trapezoid} {H : Finset Key} {s : Side} {x : ℝ}
    (h : inside c H s x) :
    AtHeight c H x s ∧ s ≠ c.bottom ∧ s ≠ c.top := by
  obtain ⟨hs,_,ha,l,u⟩ := h
  refine ⟨⟨hs,ha,l.le,u.le⟩, ?_, ?_⟩
  · intro e; rw [c.lower, e] at l; exact lt_irrefl _ l
  · intro e; rw [c.upper, e] at u; exact lt_irrefl _ u

theorem break_column {c : Trapezoid} {H : Finset Key} {s : Side} {x : ℝ}
    (h : (s,x) ∈ breaks c H) : x ∈ columns c H := by
  rcases Finset.mem_union.mp h with h | h
  · exact marked_column h
  · exact (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2

theorem inside_lone {c : Trapezoid} {H : Finset Key} {s : Side} {x : ℝ}
    (h : x ∈ arcDomain c H s) : lone c H x s := by
  obtain ⟨ha,hb,ht⟩ := inner_info h.1
  exact ha.alone h.1.2.1 (fun hm => h.2 (Finset.mem_union_left _ hm)) hb ht

end
end Lumii.PlaneCut.Wall
