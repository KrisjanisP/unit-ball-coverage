import Lumii.PlaneCut.Reduce.Profile
import Lumii.PlaneCut.Weighted.Execute

/-!
`profile` measures the reference traversal on distinct keys.
`measure` runs the weighted list program once and reports its two
natural-number counters as reals, relative to the original label count.
-/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut
noncomputable section
open scoped Classical
open Trapezoid

namespace Reduce.Machine

variable {C : Catalogue Key} (M : Machine C)

def search (B : Builder Trapezoid) (S : Finset Key) (w v : Weight) : Tally :=
  if S = ∅ then ⟨(0,0),0,0⟩ else
    let b := boxRadius S
    runTally B w v (M.work B) (M.frame B) (Nat.log B.ρ S.card) (B.start S) 0
      (point b b, ∑ k ∈ S, v k)

def time (B : Builder Trapezoid) := max 0 (workFactor B (M.scaleWork B) M.exponent)
def space (B : Builder Trapezoid) := 4 * M.scaleFrame B

theorem space_pos (B : Builder Trapezoid) : 0 ≤ M.space B :=
  mul_nonneg (by norm_num) (add_nonneg (reserveFactor_nonneg C B) (M.space_nonneg _))

theorem search_spec {B : Builder Trapezoid} (hb : Builds B) (hg : UsesBands B)
    (df : B.features = Wall.drawing.features) (dp : B.pieces = Wall.drawing.pieces)
    {S : Finset Key} (hp : Positive S) (w v : Weight) :
    let r := M.search B S w v
    r.answer = Trapezoid.solve B S w v ∧
      r.totalWork ≤ M.time B * (S.card : ℝ)^2 ∧ r.peakFrame ≤ M.space B * S.card := by
  have ht : 0 ≤ M.time B := le_max_left _ _
  have hs := M.space_pos B
  unfold search Trapezoid.solve
  split
  · exact ⟨rfl,by positivity,by positivity⟩
  · rename_i h
    have hf := Finset.nonempty_iff_ne_empty.mpr h
    have t := M.profile hb df dp hp hf
    rw [runTally_eq hb hg hp _ _ _ _ (Builder.start_record hb.toDraws hp)]
    exact ⟨rfl,t.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)),t.2⟩

end Reduce.Machine

namespace Stopped

open Trace

def compiled := engine.builder Construction.settings

theorem compiled_eq : compiled = builder :=
  engine.builder_eq Construction.settings

def profile (A : Finset Key) (w v : Weight) := engine.search compiled A w v

theorem profile_spec {A : Finset Key} (hp : Positive A) (w v : Weight) :
    let r := profile A w v
    r.answer = solve A w v ∧ r.totalWork ≤ engine.time builder * (A.card : ℝ)^2 ∧
      r.peakFrame ≤ engine.space builder * A.card := by
  unfold profile
  rw [compiled_eq]
  exact engine.search_spec builds ⟨fun _ => rfl,fun _ => rfl⟩ rfl rfl hp w v

variable {α : Type*}

/-- `execute_indexed` permits any enumeration of these input labels. -/
def measure (A : Finset α) (f : α → Key) (w v : α → ℝ) : Tally :=
  let r := execute (Input.rows A f w v)
  ⟨r.answer,r.spent,r.space⟩

/-- One run returns the optimum and meets both charge bounds. The
constants are fixed before the input, including its index type. -/
theorem measure_spec (A : Finset α) (f : α → Key) (w v : α → ℝ)
    (hp : ∀ i ∈ A, 0 < (f i).2) (hn : ∀ i ∈ A, 0 ≤ w i ∧ 0 ≤ v i) :
    let r := measure A f w v
    r.answer.2 = inputScore A f w v r.answer.1 ∧
    (∀ x, inputScore A f w v x ≤ r.answer.2) ∧
    r.totalWork ≤ timeConstant * ((A.card : ℝ)+1)^2 ∧
    r.peakFrame ≤ spaceConstant * ((A.card : ℝ)+1) := by
  obtain ⟨eq,hw,hs⟩ := execute_indexed A f w v (List.Perm.refl _) hp
  have h := indexed_spec A f w v hp hn
  simp only [measure,eq]
  exact ⟨h.1,h.2,hw,hs⟩

end Stopped
end
end Lumii.PlaneCut
