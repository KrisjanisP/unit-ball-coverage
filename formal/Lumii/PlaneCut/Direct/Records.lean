import Lumii.PlaneCut.Direct.Contacts
import Lumii.PlaneCut.Wall.Drawing

/-!
Saved geometry consists of two abscissae and two side tags for a
cell, or the data of a vertex, open wall or open semicircle arc for a
cut. Continuity and domain conditions are proof fields. Paths and
contact functions are reconstructed from the tags.
-/

open Lumii.SphereChart Set
namespace Lumii.PlaneCut.Direct
noncomputable section

def height : Side → ℝ → ℝ
  | .flat y, _ => y
  | .arc s u, x => arcOrdinate s u x

theorem height_eq (a : Side) : height a = a.height := by
  funext x
  cases a with
  | flat => rfl
  | arc s u => exact (arcOrdinate_eq s u x).symm

structure Cell where
  lo : ℝ
  hi : ℝ
  bottom : Side
  top : Side
  proper : lo < hi
  gap : ∀ t ∈ Ioo lo hi, bottom.height t < top.height t
  low : ∀ t ∈ Icc lo hi, 0 ≤ Wall.rad bottom t
  high : ∀ t ∈ Icc lo hi, 0 ≤ Wall.rad top t

namespace Cell

private theorem def_iff (b : Band) (s : Side) :
    s.defined b ↔ ∀ t ∈ Icc b.lo b.hi, 0 ≤ Wall.rad s t := by
  cases s with
  | flat => simp [Side.defined,Wall.rad]
  | arc => rfl

def save (c : Trapezoid) : Cell :=
  ⟨c.band.lo,c.band.hi,c.bottom,c.top,c.band.proper,
    by rw [← c.lower, ← c.upper]; exact c.band.gap,
    (def_iff _ _).mp c.bottom_defined,(def_iff _ _).mp c.top_defined⟩

def expand (c : Cell) : Trapezoid :=
  let b : Band := ⟨c.lo,c.hi,c.proper,height c.bottom,height c.top,
    by rw [height_eq]; exact Wall.height_cont _,
    by rw [height_eq]; exact Wall.height_cont _,
    by rw [height_eq,height_eq]; exact c.gap⟩
  ⟨b,c.bottom,c.top,height_eq _,height_eq _,(def_iff b _).mpr c.low,(def_iff b _).mpr c.high⟩

@[simp] theorem expand_save (c : Trapezoid) : (save c).expand = c := by
  rcases c with ⟨⟨l,r,h,f,g,hf,hg,hgap⟩,s,t,h1,h2,hs,ht⟩
  dsimp only at h1 h2
  subst f g
  simp only [expand,save,height_eq]

@[simp] theorem save_expand (c : Cell) : save c.expand = c := rfl

end Cell

inductive Segment where
  | wall (x lo hi : ℝ) (h : lo < hi)
  | arc (s : Key) (u : Bool) (lo hi : ℝ) (h : lo < hi)
      (hd : ∀ t ∈ Ioo lo hi, 0 ≤ s.2 - (t - s.1 0)^2)

namespace Segment

def lo : Segment → ℝ
  | .wall _ l _ _ | .arc _ _ l _ _ _ => l

def hi : Segment → ℝ
  | .wall _ _ r _ | .arc _ _ _ r _ _ => r

def edge : Segment → Edge
  | .wall x l r h => Edge.wall x l r h
  | .arc s u l r h hd => Edge.arc s u l r h hd

theorem lo_eq (z : Segment) : z.lo = z.edge.lo := by cases z <;> rfl
theorem hi_eq (z : Segment) : z.hi = z.edge.hi := by cases z <;> rfl

def hits : Segment → Key → List ℝ
  | .wall x l r _ => Direct.wall x l r
  | .arc s u l r _ _ => Direct.arc s u l r

def path : Segment → ℝ → Plane
  | .wall x _ _ _, t => point x t
  | .arc s u _ _ _ _, t => point t (arcOrdinate s u t)

theorem path_eq (z : Segment) : z.path = z.edge.path := by
  funext t
  cases z with
  | wall => rfl
  | arc s u => simp only [path,← arcOrdinate_eq]; rfl

theorem hits_spec (z : Segment) (k : Key) :
    (z.hits k).Nodup ∧ (z.hits k).toFinset = z.edge.contacts k ∧ (z.hits k).length ≤ 2 := by
  cases z with
  | wall => exact wall_spec _ _ _ _
  | arc => exact arc_spec _ _ _ _ _

end Segment

inductive Cut where
  | vertex (x : Plane)
  | edge (z : Segment)

def Cut.feature : Cut → Feature
  | .vertex x => .vertex x
  | .edge z => .edge z.edge

def cuts (H : Finset Key) (c : Trapezoid) : List Cut :=
  if H = ∅ then [] else
    Wall.emit (Wall.nodes c H) (fun z => .vertex (point z.val.1 z.val.2)) ++
    Wall.emit (Wall.arcs c H) (fun z => .edge (.arc (Wall.branch z.val.1).1
      (Wall.branch z.val.1).2 z.val.2.1 z.val.2.2 (Wall.arc_spec z).1 (Wall.curve_rad z))) ++
    Wall.emit (Wall.walls c H) (fun w => .edge (.wall w.val.1 w.val.2.1 w.val.2.2
      (Finset.mem_filter.mp (Wall.wall_iff.mp w.property).2.2.1).2.1))

theorem cuts_spec (H : Finset Key) (c : Trapezoid) :
    (cuts H c).map Cut.feature = Wall.drawing.features H c := by
  simp only [cuts,Wall.drawing]
  split
  · rfl
  · simp only [Wall.features,Wall.rims,Wall.vertices,Wall.curves,Wall.verticals,
      Wall.emit,List.map_append,List.map_map]
    rfl

end
end Lumii.PlaneCut.Direct
