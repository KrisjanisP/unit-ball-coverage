import Lumii.PlaneCut.Ram.Generator.Recipe
import Lumii.PlaneCut.Ram.Generator.Table
import Lumii.PlaneCut.Ram.Compress

/-!
A single segment generates both ordered catalogues, removes duplicates
and initializes the mask summaries. Its code and the charge multiplier
are fixed before any request, including requests at unbounded widths.
-/

namespace Lumii.PlaneCut.Ram.Generator
noncomputable section

theorem initializer : ∃ p c, Halve.BuildsRows p c := by
  obtain ⟨p,c,h⟩ := (raw Trace.cellMasks.recipe).append (raw Trace.pairMasks.recipe)
  exact ⟨tables p,multiplier c,builds h⟩

theorem halver : ∃ p c, Compress.Halves Trace.engine p c := by
  obtain ⟨p,c,h⟩ := initializer
  exact ⟨Halve.part p,Halve.factor c,h.halves⟩

theorem compression (ρ : ℕ) (hr : 0 < ρ) :
    ∃ (p : Part) (c : ℕ), ∀ (h : ℕ) (X : List Key), X.length = 2^h →
      ∀ (s L A S : List ℝ),
      let r := Trace.engine.runPadded ρ h X
      p.Runs ⟨(h:ℝ)::((2^h:ℕ):ℝ)::s,flatten Pad.key3 X ++ L,A,S⟩
        ⟨(r.kept.length:ℝ)::s,flatten Pad.key3 r.kept ++ L,A,S⟩
        (c*r.spent) (c*r.space+s.length+L.length+A.length+S.length) := by
  obtain ⟨q,b,hq⟩ := halver
  exact ⟨Compress.part (Trace.catalogue.rootExp ρ) q,Compress.factor (Trace.catalogue.rootExp ρ) b,
    fun h X hx s L A S => Compress.run hq ρ h hr X hx s L A S⟩

end
end Lumii.PlaneCut.Ram.Generator
