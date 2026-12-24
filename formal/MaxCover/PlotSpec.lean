import Lumii.PlaneCut.Ram.Unroll.Compile

/-! Exact stack regressions for the generated bounded plotter, without evaluating its ROM. -/

namespace MaxCover.PlotSpec
open Lumii.SphereChart Lumii.PlaneCut Lumii.PlaneCut.Ram
open Rewrite

noncomputable section

def compiled : Part × ℕ := Unroll.compile Trace.cellMasks.recipe Trace.pairMasks.recipe 2 1 3

def parent : Direct.Cell := Direct.Cell.save (Trapezoid.square 4)

def auxSuffix : List ℝ := [41, 43]

private def request (X : List Key) : Local.Request :=
  ⟨X, 5, 7, parent, 11, 13, (point 17 19, 23)⟩

def emptyRequest : Local.Request := request []

theorem empty_chosen : emptyRequest.chosen 2 1 = ∅ := by
  have h : ¬ emptyRequest.X.toFinset.Nonempty := by
    simp [emptyRequest, request]
  simp only [Local.Request.chosen, Reduce.Table.select, dite_eq_right h]

theorem empty_drawing :
    Direct.cuts (emptyRequest.chosen 2 1) parent.expand = [] ∧
      (Wall.drawing.pieces (emptyRequest.chosen 2 1) parent.expand).map Direct.Cell.save =
        [parent] := by
  rw [empty_chosen]
  simp [Direct.cuts, Wall.drawing]

/-- The first six words are the cut frame, and the next six are the one-child ticket. -/
theorem empty_done : emptyRequest.done 2 1 =
    ⟨[0, 5, 13, 17, 19, 23, 1, 5, 2, 7, 11, 13], [], List.ofFn (cellWords parent), []⟩ := by
  obtain ⟨hF, hU⟩ := empty_drawing
  have hc : emptyRequest.c = parent := rfl
  simp only [Local.Request.done, hc, hF, hU, flatten, List.flatMap_nil, List.flatMap_cons,
    List.append_nil, List.reverse_singleton, List.length_nil, List.length_singleton]
  rfl

theorem empty_run :
    compiled.1.Runs ((emptyRequest.start 2).join ⟨[], [], [], auxSuffix⟩)
      ⟨[0, 5, 13, 17, 19, 23, 1, 5, 2, 7, 11, 13], [], List.ofFn (cellWords parent), [41, 43]⟩
      compiled.2 (compiled.2 + 2) := by
  have h := Unroll.compile_runs 2 1 3 emptyRequest (by decide) auxSuffix
  rw [empty_done, show auxSuffix.length = 2 from rfl] at h
  simpa only [compiled, Quad.join, auxSuffix, List.append_nil, List.nil_append] using h

def a : Key := (point (-1) 0, 1)

def b : Key := (point 1 0, 1)

def contact : Plane := point 0 0

def oddRequest : Local.Request := request [a, a, b]

theorem odd_external_tangent :
    0 < Real.sqrt a.2 ∧ 0 < Real.sqrt b.2 ∧ a ≠ b ∧
      a ∈ oddRequest.X ∧ b ∈ oddRequest.X ∧ contact ∈ parent.expand.band.region ∧
      ‖contact - a.1‖ ^ 2 = a.2 ∧ ‖contact - b.1‖ ^ 2 = b.2 ∧
      dist a.1 b.1 = Real.sqrt a.2 + Real.sqrt b.2 := by
  refine ⟨by norm_num [a], by norm_num [b], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hx := congrArg (fun k : Key => k.1 0) h
    norm_num [a, b, point] at hx
  · simp [oddRequest, request]
  · simp [oddRequest, request]
  · rw [parent, Direct.Cell.expand_save, Trapezoid.square_region 4 (by norm_num)]
    norm_num [box, contact, point]
  · norm_num [a, contact, norm_sq_plane, point]
  · norm_num [b, contact, norm_sq_plane, point]
  · have hd : dist a.1 b.1 = 2 := by
      rw [← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2), dist_eq_norm]
      norm_num [a, b, norm_sq_plane, point]
    rw [hd]
    norm_num [a, b]

def oddFixed : Local.Fixed 3 := ⟨oddRequest, rfl⟩

theorem odd_sites :
    (Unroll.sites 3).map (fun k => k.val ((Local.source 2 3).read oddFixed)) = [a, a, b] :=
  Unroll.sites_correct 2 oddFixed

theorem odd_header :
    let v := (Local.source 2 3).read oddFixed
    (Unroll.header 3 18).val v = 5 ∧ (Unroll.header 3 7).val v = 7 ∧
      (Unroll.header 3 6).val v = 11 ∧ (Unroll.header 3 5).val v = 13 ∧
      (Unroll.header 3 2).val v = 17 ∧ (Unroll.header 3 1).val v = 19 ∧
      (Unroll.header 3 0).val v = 23 :=
  Unroll.header_correct 2 oddFixed

theorem odd_frame :
    let v := (Local.source 2 3).read oddFixed
    ((Unroll.readFrame 3).eval v).Rep v parent.expand :=
  Unroll.readFrame_correct 2 oddFixed

private theorem greedy_slots (P : Finset Key) (hp : P.Nonempty)
    (V : ℕ → List Key → ℝ) (i : ℕ) (A : List Key) (hA : ∀ k ∈ A, k ∈ P) :
    (Sample.greedy P hp V i A).length = i + A.length ∧
      ∀ k ∈ Sample.greedy P hp V i A, k ∈ P := by
  induction i generalizing A with
  | zero => exact ⟨(Nat.zero_add _).symm, hA⟩
  | succ i ih =>
    rw [Sample.greedy]
    let k := Sample.pick P hp (fun k => V i (k :: A))
    have hmem : ∀ l ∈ k :: A, l ∈ P := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Sample.pick_mem P hp _
      · exact hA l hl
    obtain ⟨hL, hm⟩ := ih (k :: A) hmem
    refine ⟨?_, hm⟩
    rw [hL, List.length_cons]
    omega

private theorem odd_chosen_spec :
    (oddRequest.chosen 2 1).Nonempty ∧ oddRequest.chosen 2 1 ⊆ oddRequest.X.toFinset := by
  have hp : oddRequest.X.toFinset.Nonempty := by simp [oddRequest, request]
  rw [Local.Request.chosen, Reduce.Table.select, dite_eq_left hp, Reduce.Table.draws_spec]
  let V := Reduce.Table.rowsPotential parent.expand 2 8 oddRequest.X
    (Trace.engine.finish oddRequest.X).1
  let L := Sample.greedy oddRequest.X.toFinset hp V 8 []
  change L.toFinset.Nonempty ∧ L.toFinset ⊆ oddRequest.X.toFinset
  obtain ⟨hL, hm⟩ := greedy_slots _ hp V 8 [] (by simp)
  refine ⟨(List.toFinset_nonempty_iff L).mpr ?_, fun _ hk => hm _ (List.mem_toFinset.mp hk)⟩
  intro h
  change L.length = 8 at hL
  rw [h] at hL
  contradiction

theorem odd_chosen_nonempty : (oddRequest.chosen 2 1).Nonempty := odd_chosen_spec.1

def oddCuts : List Direct.Cut := Direct.cuts (oddRequest.chosen 2 1) parent.expand

def oddChildren : List Direct.Cell :=
  (Wall.drawing.pieces (oddRequest.chosen 2 1) parent.expand).map Direct.Cell.save

/-- Either sampled key suffices to put the tangency point on an emitted cut. -/
theorem odd_contact_on_cut : ∃ f ∈ oddCuts, contact ∈ f.feature.region := by
  obtain ⟨_, _, _, _, _, hbox, ha, hb, _⟩ := odd_external_tangent
  obtain ⟨k, hk⟩ := odd_chosen_nonempty
  have hl := List.mem_toFinset.mp (odd_chosen_spec.2 hk)
  have hkey : k = a ∨ k = b := by simpa [oddRequest, request] using hl
  have hdist : ‖contact - k.1‖ ^ 2 = k.2 := by
    rcases hkey with rfl | rfl
    · exact ha
    · exact hb
  obtain ⟨f, hf, hz⟩ := Wall.sampled_cut hbox hk hdist
  have hm : f ∈ oddCuts.map Direct.Cut.feature := by
    rw [oddCuts, Direct.cuts_spec]
    simpa only [Wall.drawing, ite_eq_right odd_chosen_nonempty.ne_empty] using hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
  exact ⟨g, hg, hz⟩

/-- The canonical cuts go on the left tape; the children are packed in reverse on the right. -/
def oddPacked : Stacks :=
  ⟨[(oddCuts.length : ℝ), 5, 13, 17, 19, 23, (oddChildren.length : ℝ), 5, 2, 7, 11, 13],
    flatten cutWords oddCuts, flatten cellWords oddChildren.reverse, [41, 43]⟩

theorem odd_done : (oddRequest.done 2 1).join ⟨[], [], [], auxSuffix⟩ = oddPacked := by
  simp only [Quad.join, List.append_nil, List.nil_append, auxSuffix, Local.Request.done]
  rfl

theorem odd_run :
    compiled.1.Runs ((oddRequest.start 2).join ⟨[], [], [], auxSuffix⟩) oddPacked
      compiled.2 (compiled.2 + 2) := by
  have h := Unroll.compile_runs 2 1 3 oddRequest (by decide) auxSuffix
  rw [odd_done, show auxSuffix.length = 2 from rfl] at h
  exact h

end
end MaxCover.PlotSpec
