import Lumii.PlaneCut.Ram.Unroll.Fibre
import Lumii.PlaneCut.Ram.Unroll.Strips
import Lumii.PlaneCut.Ram.Words
import Lumii.PlaneCut.Direct.Records

/-!
Emit the cut tape as three separately ordered runs. Each record has six
words, including its tag; the count is in records, not words.
-/

namespace Lumii.PlaneCut.Ram.Unroll
namespace Frame

variable {n : ℕ} {f : Frame n} {v : Fin n → ℝ} {c : Trapezoid}

def arcs (f : Frame n) (A : Batch n (Site n)) : Batch n (Bound n × XY n) :=
  (f.tokens A).strips (f.columns A) (f.arcDomain A)

theorem Rep.arcs {A : Batch n (Site n)} {H : Finset Key}
    (h : f.Rep v c) (ha : A.Rep v (fun k => k.val v) H) :
    (f.arcs A).Rep v (Prod.map (fun s => s.val v)
      (Prod.map (fun x => x.val v) (fun y => y.val v))) (Wall.arcs c H) :=
  (h.tokens ha).strips (h.columns ha) (h.arcDomain ha)

private def vertexWords (z : XY n) : Fin 6 → Expr n :=
  ![.zero, z.1, z.2, .zero, .zero, .zero]

private def arcWords (a : Bound n × XY n) : Fin 6 → Expr n :=
  match a.1 with
  | .flat _ => ![literal 2, .zero, .zero, .zero, a.2.1, a.2.2]
  | .arc k u => ![if u then literal 3 else literal 2, k.x, k.y, k.r, a.2.1, a.2.2]

private def wallWords (w : Expr n × XY n) : Fin 6 → Expr n :=
  ![.one, w.1, .zero, .zero, w.2.1, w.2.2]

private def pack {α : Type} (w : α → Fin 6 → Expr n) (L : List α) : List (Expr n) :=
  L.flatMap fun a => List.ofFn (w a)

def cuts (f : Frame n) (L : List (Site n)) : Branch n (ℕ × List (Expr n)) :=
  if L.isEmpty then .ret (0, []) else do
    let A := Batch.plain L
    let xy := lexPair Expr.weak Expr.weak
    let V ← (f.nodes A).ordered xy
    let C ← (f.arcs A).ordered (lexPair Bound.leE xy)
    let W ← (f.walls A).ordered (lexPair Expr.weak xy)
    .ret (V.length + C.length + W.length, pack vertexWords V ++ pack arcWords C ++ pack wallWords W)

private theorem emitWords {α β : Type} [Wall.Rank β] {S : Finset β} {d : α → β}
    {L : List α} (hl : L.map d = (Listing.enumerate S.attach).map Subtype.val)
    (mk : ↥S → Direct.Cut) (w : α → Fin 6 → Expr n) (g : β → Fin 6 → ℝ)
    (he : ∀ z, cutWords (mk z) = g z.val)
    (hw : ∀ a i, (w a i).val v = g (d a) i) :
    L.length = (Wall.emit S mk).length ∧
      (pack w L).map (fun e => e.val v) = flatten cutWords (Wall.emit S mk) := by
  constructor
  · simpa only [Wall.emit, List.length_map] using congrArg List.length hl
  · calc
      _ = flatten g (L.map d) := by
        simp only [pack, List.map_flatMap, List.map_ofFn, Function.comp_def, hw, flatten,
          List.flatMap_map]
      _ = _ := by simp only [hl, flatten, Wall.emit, List.flatMap_map, he]

private noncomputable def arcData (a : Wall.Strip Side) : Fin 6 → ℝ :=
  let k := Wall.branch a.1
  ![if k.2 then 3 else 2, k.1.1 0, k.1.1 1, k.1.2, a.2.1, a.2.2]

private theorem val_arcWords (v : Fin n → ℝ) (a : Bound n × XY n) (i : Fin 6) :
    (arcWords a i).val v = arcData (a.1.val v, a.2.1.val v, a.2.2.val v) i := by
  rcases a with ⟨s, l, r⟩
  cases s with
  | flat y =>
    fin_cases i <;> first | rfl | simp [arcWords, arcData, Bound.val, Wall.branch]
  | arc k u =>
    cases u <;> fin_cases i <;> first | rfl | simp [arcWords, arcData, Bound.val, Wall.branch]

theorem Rep.cuts {L : List (Site n)} {H : Finset Key} (h : f.Rep v c)
    (ha : (Batch.plain L).Rep v (fun k => k.val v) H) :
    let z := (f.cuts L).eval v
    z.1 = (Direct.cuts H c).length ∧
      z.2.map (fun e => e.val v) = flatten cutWords (Direct.cuts H c) := by
  classical
  have hempty : H = ∅ ↔ L = [] := by
    have he : H = (L.map (fun k => k.val v)).toFinset :=
      Finset.ext fun b => (ha b).trans ((Batch.rep_plain L v (fun k => k.val v)) b).symm
    rw [he, List.toFinset_eq_empty_iff, List.map_eq_nil_iff]
  by_cases hl : L = []
  · simp [Frame.cuts, Direct.cuts, hempty.mpr hl, hl, flatten]
  have xy := yes_lexPair (yes_rankReal v) (yes_rankReal v)
  have hv := emitWords (v := v) ((h.nodes ha).records xy)
    (fun z => .vertex (point z.val.1 z.val.2)) vertexWords
    (fun z => ![0, z.1, z.2, 0, 0, 0]) (fun _ => rfl) (by intro a i; fin_cases i <;> rfl)
  have hc := emitWords (v := v) ((h.arcs ha).records (yes_lexPair (yes_rankBound v) xy))
    (fun z => .edge (.arc (Wall.branch z.val.1).1 (Wall.branch z.val.1).2 z.val.2.1 z.val.2.2
      (Wall.arc_spec z).1 (Wall.curve_rad z))) arcWords arcData (fun _ => rfl) (val_arcWords v)
  have hw := emitWords (v := v) ((h.walls ha).records (yes_lexPair (yes_rankReal v) xy))
    (fun w => .edge (.wall w.val.1 w.val.2.1 w.val.2.2
      (Finset.mem_filter.mp (Wall.wall_iff.mp w.property).2.2.1).2.1)) wallWords
    (fun w => ![1, w.1, 0, 0, w.2.1, w.2.2]) (fun _ => rfl) (by intro a i; fin_cases i <;> rfl)
  simp only [Frame.cuts, List.isEmpty_iff, ite_eq_right hl, Branch.eval_bindM, Branch.eval_ret,
    Direct.cuts, ite_eq_right (mt hempty.mp hl), List.length_append, List.map_append,
    hv.1, hc.1, hw.1, hv.2, hc.2, hw.2, flatten, List.flatMap_append, and_self]

end Frame
end Lumii.PlaneCut.Ram.Unroll
