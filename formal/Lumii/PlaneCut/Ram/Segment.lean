import Lumii.PlaneCut.Ram.Pair
import Lumii.PlaneCut.Ram.Edges
import Lumii.PlaneCut.Ram.Peak

/-!
Use the stack programs at the variable-size part of an edge sweep:
one contact list per input row and one path evaluation per score read.
-/

open Lumii.SphereChart
namespace Lumii.PlaneCut.Ram
noncomputable section
open Direct

def markExpr : Expr 3 := .add (.load 0) (.root (.load 2))
def mark (k : Key) : Plane :=
  point (markExpr.compute ![k.1 0,k.1 1,k.2]) (k.1 1)

theorem mark_eq (k : Key) : mark k = PlanarCandidates.rightMark k := by
  rw [plane_eq_iff]
  simp [mark,markExpr,Expr.compute_eq,Expr.val,point,PlanarCandidates.rightMark,PiLp.add_apply]

theorem mark_size : markExpr.code.length = 4 := by decide

def hits : Segment → Key → List ℝ
  | .wall x l r _ => Edge.wall x l r
  | .arc s u l r _ _ => fun k =>
    (((Pair.contacts s k).filter (Edge.accept s u l r)).map (fun p => p 0)).dedup

theorem hits_eq (z : Segment) : hits z = z.hits := by
  funext k
  cases z with
  | wall => exact Edge.wall_eq ..
  | arc s u l r =>
    have eq := funext (Edge.accept_eq s u l r)
    simp only [hits,Pair.contacts_eq,eq]
    rfl

def path : Segment → ℝ → Plane
  | .wall x _ _ _, t => point x t
  | .arc k u _ _ _ _, t => point t (Edge.ordinate k u t)

theorem path_eq (z : Segment) : path z = z.path := by
  funext t
  cases z with
  | wall => rfl
  | arc => simp only [path,Edge.ordinate_eq,Segment.path]

/-- Sum of scalar program lengths, including the worst-case coordinate
programs even for rejected pairs and tangencies. -/
def contactWork : Segment → Key → ℕ
  | .wall .., _ => Edge.wallWork
  | .arc s .., k => Pair.work + (Pair.contacts s k).length * Edge.acceptWork

def contactCap := max Edge.wallWork (Pair.work + 2*Edge.acceptWork)

theorem contact_le (z : Segment) (k : Key) : contactWork z k ≤ contactCap := by
  cases z with
  | wall => exact le_max_left _ _
  | arc s =>
    simp only [contactWork,Pair.contacts_eq]
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (pair_spec s k).2.2) _)
      (le_max_right _ _)

theorem contactCap_eq : contactCap = 863 := by
  rw [contactCap,Edge.wallWork_eq,Pair.work_eq,Edge.acceptWork_eq]; decide

theorem scalar_peaks :
    [Pair.valid,Pair.px,Pair.py,Pair.mx,Pair.my,
     Edge.wallTest true,Edge.wallTest false,Edge.wallRoot true,Edge.wallRoot false].all
      (fun p => decide (p.peak ≤ 54)) = true ∧
    Edge.ordinateExpr.peak ≤ 54 ∧ Edge.acceptExpr.peak ≤ 54 := by decide

end
end Lumii.PlaneCut.Ram
