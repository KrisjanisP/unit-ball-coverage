import Lumii.PlaneCut.Ram.Unroll.Read
import Lumii.PlaneCut.Ram.Unroll.Rows
import Lumii.PlaneCut.Ram.Unroll.Select
import Lumii.PlaneCut.Ram.Unroll.Cuts
import Lumii.PlaneCut.Ram.Unroll.Children
import Lumii.PlaneCut.Ram.Local.Plot

/-! Assemble the bounded splitter as a computable rewrite tree. -/

namespace Lumii.PlaneCut.Ram.Unroll

private def plotQuad (ρ m : ℕ) (F U : ℕ × List (Expr (width m))) :
    Rewrite.Quad (Expr (width m)) :=
  ⟨[literal F.1, header m 18, header m 5, header m 2, header m 1, header m 0,
    literal U.1, header m 18, literal ρ, header m 7, header m 6, header m 5],
    F.2, U.2, []⟩

def plot (a b : Trace.Recipe .direct Key) (ρ j m : ℕ) : Rewrite.Tree Unit (width m) :=
  Branch.emit do
    let f ← readFrame m
    let table ← finish a b (sites m)
    let L ← f.select ρ j (sites m) table
    let F ← f.cuts L
    let U ← f.children L
    .ret (plotQuad ρ m F U)

theorem plot_correct (ρ j m : ℕ) (u : Local.Fixed m) :
    (plot Trace.cellMasks.recipe Trace.pairMasks.recipe ρ j m).eval
      ((Local.source ρ m).read u) = ((), u.val.done ρ j) := by
  let v : Fin (width m) → ℝ := (Local.source ρ m).read u
  let f := (readFrame m).eval v
  let table := (finish Trace.cellMasks.recipe Trace.pairMasks.recipe (sites m)).eval v
  let L := (f.select ρ j (sites m) table).eval v
  let F := (f.cuts L).eval v
  let U := (f.children L).eval v
  have hf : f.Rep v u.val.c.expand := readFrame_correct ρ u
  have hsites : decode v (sites m) = u.val.X := sites_correct ρ u
  have htable : table.map (decode v) = (Trace.engine.finish u.val.X).1 := by
    simpa only [hsites] using finish_engine (sites m) v
  have hL : (Batch.plain L).Rep v (fun k => k.val v) (u.val.chosen ρ j) := by
    simpa only [hsites, htable, Local.Request.chosen] using hf.select ρ j (sites m) table
  have hcuts : F.1 = (Direct.cuts (u.val.chosen ρ j) u.val.c.expand).length ∧
      F.2.map (fun e => e.val v) =
        flatten cutWords (Direct.cuts (u.val.chosen ρ j) u.val.c.expand) := hf.cuts hL
  have hchildren :
      let Z := (Wall.drawing.pieces (u.val.chosen ρ j) u.val.c.expand).map Direct.Cell.save
      U.1 = Z.length ∧ U.2.map (fun e => e.val v) = flatten cellWords Z.reverse :=
    hf.children hL
  obtain ⟨hFn, hF⟩ := hcuts
  obtain ⟨hUn, hU⟩ := hchildren
  have hheader : (header m 18).val v = (u.val.k : ℝ) ∧
      (header m 7).val v = (u.val.n : ℝ) ∧ (header m 6).val v = u.val.d ∧
      (header m 5).val v = u.val.b ∧ (header m 2).val v = u.val.r.1 0 ∧
      (header m 1).val v = u.val.r.1 1 ∧ (header m 0).val v = u.val.r.2 :=
    header_correct ρ u
  obtain ⟨hk, hn, hd, hb, hr₀, hr₁, hr₂⟩ := hheader
  change (plot Trace.cellMasks.recipe Trace.pairMasks.recipe ρ j m).eval v = _
  simp only [plot, Branch.eval_emit, Branch.eval_bindM, Branch.eval_ret]
  change ((), (plotQuad ρ m F U).map (fun e => e.val v)) = _
  simp only [plotQuad, Rewrite.Quad.map, List.map_cons, List.map_nil, val_literal,
    hk, hn, hd, hb, hr₀, hr₁, hr₂, hFn, hF, hUn, hU]
  rfl

end Lumii.PlaneCut.Ram.Unroll
