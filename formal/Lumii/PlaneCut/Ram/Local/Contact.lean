import Lumii.PlaneCut.Ram.Local.Geo
import Lumii.PlaneCut.Ram.Local.Bunch
import Lumii.PlaneCut.Wall.SideContacts
import Lumii.PlaneCut.Direct.Contacts

/-! On a settled path the circle and side contact sets have numerical representatives. -/

open Lumii.SphereChart

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter
open scoped Classical

variable {E : Env} {p : Path E} {a b s c}

private theorem pointOfNumbers {u v} (hu : Number p u) (hv : Number p v) :
    Point p (fun x => point (u x) (v x)) := by
  intro i
  fin_cases i
  · simpa [point] using hu
  · simpa [point] using hv

theorem Site.pairs (ha : Site p a) (hb : Site p b) :
    Bunch p (Point p) (fun x => PlanarCandidates.pairPoints (a x) (b x)) := by
  let dx : E.Dom → ℝ := fun x => (b x).1 0 - (a x).1 0
  let dy : E.Dom → ℝ := fun x => (b x).1 1 - (a x).1 1
  let z : E.Dom → ℝ := fun x => dx x ^ 2 + dy x ^ 2
  let t : E.Dom → ℝ := fun x => ((a x).2 - (b x).2 + z x) / (2 * z x)
  let D : E.Dom → ℝ := fun x => (a x).2 / z x - t x ^ 2
  let cx : E.Dom → ℝ := fun x => (a x).1 0 + t x * dx x
  let cy : E.Dom → ℝ := fun x => (a x).1 1 + t x * dy x
  let plus : E.Dom → Plane := fun x =>
    point (cx x + Real.sqrt (D x) * (-dy x)) (cy x + Real.sqrt (D x) * dx x)
  let minus : E.Dom → Plane := fun x =>
    point (cx x - Real.sqrt (D x) * (-dy x)) (cy x - Real.sqrt (D x) * dx x)
  have hdx : Number p dx := (hb.1 0).sub (ha.1 0)
  have hdy : Number p dy := (hb.1 1).sub (ha.1 1)
  have hz : Number p z := (hdx.pow 2).add (hdy.pow 2)
  have ht : Number p t := ((ha.2.sub hb.2).add hz).div ((Number.two p).mul hz)
  have hD : Number p D := (ha.2.div hz).sub (ht.pow 2)
  have sameCenter : Settled p (fun x => (a x).1 = (b x).1) :=
    (((ha.1 0).eq (hb.1 0)).and ((ha.1 1).eq (hb.1 1))).congr
      (Eventually.of_forall fun x => (Direct.plane_eq_iff (a x).1 (b x).1).symm)
  have raw (x : E.Dom) : Direct.pair (a x) (b x) =
      if (a x).1 = (b x).1 then [] else
        if D x < 0 then [] else @List.dedup _ Direct.planeDecEq [plus x, minus x] := by
    by_cases hc : (a x).1 = (b x).1 <;>
      simp only [Direct.pair, ← Direct.plane_eq_iff, hc, ite_true, ite_false] <;> rfl
  have asList (x : E.Dom) (q : Plane) :
      q ∈ PlanarCandidates.pairPoints (a x) (b x) ↔ q ∈ Direct.pair (a x) (b x) := by
    rw [← (Direct.pair_spec (a x) (b x)).2.1, List.mem_toFinset]
  rcases sameCenter with yes | no
  · refine (Bunch.empty p (Point p)).congr (yes.mono fun x hx => ?_)
    ext q
    simp only [asList, raw, hx, ite_true, List.not_mem_nil, Finset.notMem_empty]
  · rcases hD.lt (Number.zero p) with neg | nonneg
    · refine (Bunch.empty p (Point p)).congr ?_
      filter_upwards [no, neg] with x hx hD'
      ext q
      simp only [asList, raw, hx, ite_false, hD', ite_true, List.not_mem_nil, Finset.notMem_empty]
    · have hcx : Number p cx := (ha.1 0).add (ht.mul hdx)
      have hcy : Number p cy := (ha.1 1).add (ht.mul hdy)
      have hneg : Number p (fun x => -dy x) := by
        simpa only [zero_sub] using (Number.zero p).sub hdy
      have hx := hD.sqrt.mul hneg
      have hy := hD.sqrt.mul hdx
      have hp : Point p plus := pointOfNumbers (hcx.add hx) (hcy.add hy)
      have hm : Point p minus := pointOfNumbers (hcx.sub hx) (hcy.sub hy)
      refine ((Bunch.singleton (P := Point p) hm).insert hp).congr ?_
      filter_upwards [no, nonneg] with x hc hD'
      ext q
      simp only [asList, raw, hc, hD', ite_false, @List.mem_dedup _ Direct.planeDecEq,
        List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]

theorem Site.sides (ha : Site p a) (hs : Bound p s) :
    Bunch p (Point p) (fun x => Wall.sidePoints (a x) (s x)) := by
  rcases hs with ⟨y, hy, he⟩ | ⟨b, u, hb, he⟩
  · have hr := (ha.2.sub ((hy.sub (ha.1 1)).pow 2)).sqrt
    have hp := pointOfNumbers ((ha.1 0).add hr) hy
    have hm := pointOfNumbers ((ha.1 0).sub hr) hy
    exact ((Bunch.singleton (P := Point p) hm).insert hp).congr
      (he.mono fun x hx => by rw [hx, Wall.sidePoints])
  · exact (ha.pairs hb).congr (he.mono fun x hx => by rw [hx, Wall.sidePoints])

theorem Region.meets (hc : Region p c) (ha : Site p a) (hb : Site p b) :
    Settled p (fun x => finiteMeet (c x).band.region (a x) (b x)) :=
  ((Site.same p ha hb).not).and
    ((ha.pairs hb).ex (fun x q => q ∈ (c x).band.region) (fun _ hq => hc.mem hq))

end
end Lumii.PlaneCut.Ram.Local
