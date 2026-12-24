import Lumii.PlaneCut.Control.CPU

/-!
Initialization with bounded transitions. Reverse the input, perform
first-match insertion one comparison at a time, and restore the unequal
prefix. One more pass computes the exterior score, distinct count and
box. Successive powers of the fixed ratio determine the schedule depth.
The insertion expression in `seek` is used only in the proof field.
-/

namespace Lumii.PlaneCut.Control
noncomputable section
open Input Direct Ram

inductive Boot where
  | collect (L T : List Row) (n : ℕ)
  | ready (T : List Row) (D : Block) (n t : ℕ)
  | seek (T : List Row) (r : Row) (A B : List Row) (n t : ℕ)
      (valid : ((A.reverse ++ (Input.insert r B).1).map Row.key).Nodup)
  | rewind (T A B : List Row) (n t : ℕ)
      (valid : ((A.reverse ++ B).map Row.key).Nodup)
  | bounds (D : Block) (L : List Row) (n t k : ℕ) (x v : ℝ)
  | scale (D : Block) (n t k : ℕ) (x v : ℝ) (i p : ℕ)
  | live (cpu : CPU)

namespace Boot

def width : Boot → ℕ
  | .collect L T _ => 4 + 5*(L.length+T.length)
  | .ready T D _ _ => 5 + 5*(T.length+D.data.length)
  | .seek T _ A B _ _ _ => 11 + 5*(T.length+A.length+B.length)
  | .rewind T A B _ _ _ => 6 + 5*(T.length+A.length+B.length)
  | .bounds D L .. => 8 + 5*(D.data.length+L.length)
  | .scale D .. => 9 + 5*D.data.length
  | .live cpu => 1 + cpu.width

/-- The first transition can read just the head of the original input. -/
def start (L : List Row) : Boot := .collect L [] 0

def same (r s : Row) := decide
  (r.key.1 0 = s.key.1 0 ∧ r.key.1 1 = s.key.1 1 ∧ r.key.2 = s.key.2)

theorem same_iff (r s : Row) : same r s = true ↔ r.key = s.key := by
  rw [same,decide_eq_true_eq,Prod.ext_iff,plane_eq_iff,and_assoc]

def extent : Expr 3 := .add (.root (.add (Expr.load 0).sq (Expr.load 1).sq)) (.root (.load 2))
def radius (r : Row) := extent.compute ![r.key.1 0,r.key.1 1,r.key.2]

theorem radius_eq (r : Row) :
    radius r = Real.sqrt (r.key.1 0^2+r.key.1 1^2) + Real.sqrt r.key.2 := by
  simp only [radius,Expr.compute_eq,extent,Expr.sq,Expr.val,← sq]; rfl

theorem extent_cost : extent.code.length = 11 ∧ extent.peak = 3 := by decide

def next (P : Program) : Boot → Boot
  | .collect (r::L) T n => .collect L (r::T) (n+1)
  | .collect [] T n => .ready T ⟨[],by simp⟩ n 0
  | .ready (r::T) D n t => .seek T r [] D.data n t (insert_keys_nodup r _ D.distinct)
  | .ready [] D n t => .bounds D D.data n t 0 0 0
  | .seek T r A [] n t h => .rewind T A [r] n t h
  | .seek T r A (s::B) n t h =>
    if eq : same r s then
      .rewind T A (s.accumulate r::B) n (t+1) (by
        simpa only [Input.insert,(same_iff _ _).mp eq,↓reduceIte] using h)
    else
      .seek T r (s::A) B n (t+1) (by
        have hn : r.key ≠ s.key := mt (same_iff _ _).mpr eq
        simpa only [Input.insert,hn,↓reduceIte,List.reverse_cons,List.append_assoc,
          List.singleton_append] using h)
  | .rewind T (s::A) B n t h =>
    .rewind T A (s::B) n t (by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h)
  | .rewind T [] B n t h => .ready T ⟨B,h⟩ n t
  | .bounds D (r::L) n t k x v =>
    .bounds D L n t (k+1) (max x (radius r)) (v+r.outside)
  | .bounds D [] n t k x v =>
    if k = 0 then .live (CPU.load (halt ⟨(0,0),1+6*n+t,5*(n+1)⟩))
    else .scale D n t k (1+x) v 0 1
  | .scale D n t k x v i p =>
    let q := p * P.param.ρ
    if q ≤ k then .scale D n t k x v (i+1) q else
      .live (CPU.load (.enter i D (Cell.save (Trapezoid.square x)) k 0 (point x x,v),
        [.root (1+6*n+t) (5*(n+1))]))
  | .live x => .live (CPU.cycle P x)

end Boot
end
end Lumii.PlaneCut.Control
