import Lumii.PlaneCut.Ram.Unroll.Potential
import Lumii.PlaneCut.Ram.Unroll.Sort
import Lumii.PlaneCut.Ram.Unroll.Contact

/-!
Unroll the ordered greedy draws. Only the candidate pool is deduplicated:
the potential sees all input slots, and each draw is prepended even on a repeat.
-/

namespace Lumii.PlaneCut.Ram.Unroll

open Reduce

variable {n : ℕ} {v : Fin n → ℝ}

namespace Branch

private def improve (score : Site n → Expr n) (b a : Site n) : Branch n (Site n) :=
  .test ((score a).strict (score b)) (.ret a) (.ret b)

/-- Start at the head and scan the entire listing, including the head itself. -/
def greedy (K : List (Site n)) (V : ℕ → List (Site n) → Expr n) :
    ℕ → List (Site n) → Branch n (List (Site n))
  | 0, P => .ret P
  | i + 1, P => do
    let k ← K.foldlM (improve fun a => V i (a :: P)) (K.headD ⟨.zero, .zero, .zero⟩)
    greedy K V i (k :: P)

private theorem eval_scan {score : Site n → Expr n} {s : Key → ℝ}
    (hs : ∀ a, (score a).val v = s (a.val v)) (K : List (Site n)) (b : Site n) :
    ((K.foldlM (improve score) b).eval v).val v =
      (decode v K).foldl (fun x y => if s y < s x then y else x) (b.val v) := by
  induction K generalizing b with
  | nil => rfl
  | cons a K ih =>
    rw [List.foldlM_cons, eval_bindM, ih]
    by_cases h : s (a.val v) < s (b.val v) <;> simp [improve, hs, h, decode]

theorem eval_greedy {K : List (Site n)} {S : Finset Key} (hp : S.Nonempty)
    (hK : decode v K = Listing.enumerate S)
    {V : ℕ → List (Site n) → Expr n} {W : ℕ → List Key → ℝ}
    (hV : ∀ i P, (V i P).val v = W i (decode v P)) (i : ℕ) (P : List (Site n)) :
    decode v ((greedy K V i P).eval v) = Sample.greedy S hp W i (decode v P) := by
  have hd (z : Site n) : (K.headD z).val v = (Listing.enumerate S).head (Listing.ne_nil hp) := by
    have e : (decode v K).headD (z.val v) = (K.headD z).val v :=
      List.headD_map (f := fun a : Site n => a.val v)
    rw [← e, hK, List.headD_eq_head?_getD, List.head?_eq_some_head (Listing.ne_nil hp)]
    rfl
  induction i generalizing P with
  | zero => rfl
  | succ i ih =>
    have hs (a : Site n) : (V i (a :: P)).val v = W i (a.val v :: decode v P) :=
      hV i (a :: P)
    rw [greedy, eval_bindM, ih, Sample.greedy]
    have hc (a : Site n) : decode v (a :: P) = a.val v :: decode v P := rfl
    rw [hc, eval_scan (s := fun k => W i (k :: decode v P)) hs, hd, hK, Sample.pick]

end Branch

namespace Frame

def select (f : Frame n) (ρ j : ℕ) (L : List (Site n)) (X : List (List (Site n))) :
    Branch n (List (Site n)) :=
  if L.isEmpty then .ret [] else do
    let K ← (Batch.plain L).ordered Site.leE
    Branch.greedy K (potential f.meets ρ (4 * ρ * j) L K X) (4 * ρ * j) []

variable {f : Frame n} {c : Trapezoid}

/-- Exact draw list, in the reverse accumulation order of `Sample.greedy`. -/
theorem Rep.select_greedy (h : f.Rep v c) (ρ j : ℕ) (L : List (Site n))
    (X : List (List (Site n))) (hp : (decode v L).toFinset.Nonempty) :
    decode v ((f.select ρ j L X).eval v) =
      Sample.greedy (decode v L).toFinset hp
        (Table.rowsPotential c ρ (4 * ρ * j) (decode v L) (X.map (decode v))) (4 * ρ * j) [] := by
  have hl : L ≠ [] := by
    rintro rfl
    simp [decode] at hp
  let K := ((Batch.plain L).ordered Site.leE).eval v
  have hk : decode v K = Listing.enumerate (decode v L).toFinset :=
    (Batch.rep_plain L v (fun k => k.val v)).keys
  simp only [Frame.select, List.isEmpty_iff, ite_eq_right hl, Branch.eval_bindM]
  exact Branch.eval_greedy hp hk (V := potential f.meets ρ (4 * ρ * j) L K X)
    (W := Table.rowsPotential c ρ (4 * ρ * j) (decode v L) (X.map (decode v)))
    (fun i P => val_potential f.meets ρ (4 * ρ * j) L K X i P v c h.meets hk) _ []

theorem Rep.select (h : f.Rep v c) (ρ j : ℕ) (L : List (Site n)) (X : List (List (Site n))) :
    (Batch.plain ((f.select ρ j L X).eval v)).Rep v (fun k => k.val v)
      (Table.select c ρ j (decode v L) (X.map (decode v))).1 := by
  have he : (Table.select c ρ j (decode v L) (X.map (decode v))).1 =
      (decode v ((f.select ρ j L X).eval v)).toFinset := by
    by_cases hp : (decode v L).toFinset.Nonempty
    · simp only [Table.select, dite_eq_left hp, Table.draws_spec, h.select_greedy ρ j L X hp]
    · have hl : L = [] := by simpa [List.toFinset_nonempty_iff, decode] using hp
      simp [hl, Table.select, Frame.select, decode]
  rw [he]
  exact Batch.rep_plain _ _ _

end Frame
end Lumii.PlaneCut.Ram.Unroll
