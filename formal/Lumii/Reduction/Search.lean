import Lumii.MachineCircles
import Lumii.WeightScript

/-!
The higher-dimensional search, written as a tree of loops. A loop carries
one winner and generates children from the next index. A planar call passes
one row per input label, with zero weights on unused sides. `answer` reads
the actual point and score from the fixed planar program.
-/

open Lumii.SphereChart Lumii.PlaneCut Lumii.CapTransfer

namespace Lumii.Reduction
noncomputable section
open scoped Classical

variable {ι X Y A : Type} [Fintype ι]

def select (P : ι → Prop) (w : ι → ℝ) (i : ι) : ℝ := if P i then w i else 0

def sumAt (P : ι → Prop) (w : ι → ℝ) : ℝ := ∑ i, select P w i

def retag (f : X → Y) (r : X × ℝ) : Y × ℝ := (f r.1, r.2)

theorem retag_best (f : X → Y) (r s : X × ℝ) :
    retag f (best r s) = best (retag f r) (retag f s) :=
  WeightScript.best_map f r s

structure Chart (ι X : Type) where
  put : Plane → X
  center : ι → Plane
  sq : ι → ℝ
  pos : ∀ i, 0 < sq i
  inside : ι → Prop
  outside : ι → Prop
  full : ι → Prop

namespace Chart

def read (C : Chart ι X) (w : ι → ℝ) :=
  MachineCircles.answer C.center C.sq (select C.inside w) (select C.outside w)

def score (C : Chart ι X) (w : ι → ℝ) (x : Plane) :=
  sumAt C.full w + circleScore C.center C.sq (select C.inside w) (select C.outside w) x

def result (C : Chart ι X) (w : ι → ℝ) : X × ℝ :=
  let r := C.read w
  (C.put r.1, sumAt C.full w + r.2)

omit [Fintype ι] in
theorem nonneg (C : Chart ι X) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (i : ι) :
    0 ≤ select C.inside w i ∧ 0 ≤ select C.outside w i := by
  unfold select
  split_ifs <;> simp [hw]

theorem result_spec (C : Chart ι X) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    C.result w = (C.put (C.read w).1, C.score w (C.read w).1) ∧
      ∀ x, C.score w x ≤ (C.result w).2 := by
  obtain ⟨he, hmax⟩ := MachineCircles.answer_spec C.center C.sq
    (select C.inside w) (select C.outside w) C.pos (C.nonneg hw)
  exact ⟨Prod.ext rfl (congrArg (sumAt C.full w + ·) he), fun x => add_le_add_right (hmax x) _⟩

end Chart

inductive Search (ι X : Type) : Type 1 where
  | probe (x : X) (hit : ι → Prop)
  | planar (C : Chart ι X)
  | loop {A : Type} (first : Search ι X) (order : List A) (body : A → Search ι X)

def scan (init : X × ℝ) (order : List A) (f : A → X × ℝ) : X × ℝ :=
  order.foldl (fun r i => best r (f i)) init

theorem scan_spec (init : X × ℝ) (order : List A) (f : A → X × ℝ) :
    let r := scan init order f
    (r = init ∨ ∃ i ∈ order, r = f i) ∧ init.2 ≤ r.2 ∧ ∀ i ∈ order, (f i).2 ≤ r.2 := by
  induction order generalizing init with
  | nil => simp [scan]
  | cons i L ih =>
    obtain ⟨hm, hk, hs⟩ := ih (best init (f i))
    have he : scan init (i :: L) f = scan (best init (f i)) L f := rfl
    simp only [he]
    refine ⟨?_, (left_le_best _ _).trans hk, ?_⟩
    · rcases hm with heq | ⟨j,hj,heq⟩
      · rcases best_cases init (f i) with h | h
        · exact Or.inl (heq.trans h)
        · exact Or.inr ⟨i, by simp, heq.trans h⟩
      · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, heq⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact (right_le_best _ _).trans hk
      · exact hs j hj

theorem scan_map (g : X → Y) (init : X × ℝ) (order : List A) (f : A → X × ℝ) :
    scan (retag g init) order (fun i => retag g (f i)) = retag g (scan init order f) := by
  induction order generalizing init with
  | nil => rfl
  | cons i L ih =>
    simp only [scan, List.foldl_cons, ← retag_best]
    exact ih _

namespace Search

def run (w : ι → ℝ) : Search ι X → X × ℝ
  | .probe x P => (x, sumAt P w)
  | .planar C => C.result w
  | .loop first order body => scan (run w first) order fun i => run w (body i)

def map (g : X → Y) : Search ι X → Search ι Y
  | .probe x P => .probe (g x) P
  | .planar C => .planar { C with put := g ∘ C.put }
  | .loop first order body => .loop (map g first) order fun i => map g (body i)

theorem run_map (g : X → Y) (w : ι → ℝ) (P : Search ι X) :
    (P.map g).run w = retag g (P.run w) := by
  induction P with
  | probe x hit => rfl
  | planar C => rfl
  | loop first order body hi hb => simp only [map, run, hi, hb, scan_map]

theorem loop_spec (w : ι → ℝ) (first : Search ι X) (order : List A) (body : A → Search ι X) :
    let r := (loop first order body).run w
    (r = first.run w ∨ ∃ i ∈ order, r = (body i).run w) ∧
      (first.run w).2 ≤ r.2 ∧ ∀ i ∈ order, ((body i).run w).2 ≤ r.2 :=
  scan_spec _ _ _

end Search
end
end Lumii.Reduction
