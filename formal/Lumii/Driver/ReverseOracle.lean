import Lumii.Driver.CapOracle
import Lumii.Driver.ReverseLink
import Lumii.Driver.Reindex

/-!
The converse reduction uses two caps per planar row. Physical tape
positions serve as labels without assuming distinct geometric records.
-/

open Lumii.SphereChart Lumii.CapTransfer Lumii.SphereDepth Lumii.PlaneCut
open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver

theorem reverse_oracle :
    ∃ (E D : Part) (C : ℕ), 0 < C ∧
      ∀ P T S, CapOracle P T S →
        CircleOracle (close ((E.seq (call P)).seq D))
          (fun n => T (n*2) + C*(n+1)) (fun n => S (n*2) + C*(n+1)) := by
  obtain ⟨E,D,C,hC,hlink⟩ := reverse_link
  refine ⟨E,D,C,hC,?_⟩
  intro P T S hP I _ z q w v hpos hnonneg L hL
  let n := Fintype.card I
  let f : I → Input.Row := fun i => ⟨(z i,Real.sqrt (q i)),w i,v i⟩
  obtain ⟨e,hLeq⟩ := reindex_rows f L hL
  let z' : Fin n → Plane := z ∘ e
  let q' : Fin n → ℝ := q ∘ e
  let w' : Fin n → ℝ := w ∘ e
  let v' : Fin n → ℝ := v ∘ e
  have hpos' : ∀ i, 0 < q' i := fun i => hpos (e i)
  have hnonneg' : ∀ i, 0 ≤ w' i ∧ 0 ≤ v' i := fun i => hnonneg (e i)
  let a := planarCapNormal z' q' w' v'
  let b := planarCapThreshold z' q' w' v'
  let wt := planarCapWeight z' q' w' v'
  let j := pairIndex n
  obtain ⟨p,hunit,hval,hmax,hrun⟩ := hP (n*2) (a ∘ j) (b ∘ j) (wt ∘ j)
    (fun i => planarCapWeight_nonneg z' q' w' v' hnonneg' (j i))
  have hcap (u : Space) : capWeight a b wt u =
      capWeight (a ∘ j) (b ∘ j) (wt ∘ j) u := by
    unfold capWeight
    rw [← j.sum_comp]
    rfl
  have hscore : p.2 = circleScore z q w v (planarPointOfCap z' q' p.1) :=
    (hval.trans (hcap p.1).symm).trans
      ((circleScore_planarPointOfCap z' q' w' v' hpos' hunit).symm.trans
        (reindex_score e z q w v _))
  have hbound (x : Plane) : circleScore z q w v x ≤ p.2 := by
    rw [← reindex_score e z q w v x,← capWeight_planarCaps_lift,hcap]
    exact hmax (lift x) (norm_lift x)
  have hL' : L = inputRows z' q' w' v' := hLeq
  refine ⟨(planarPointOfCap z' q' p.1,p.2),hscore,hbound,?_⟩
  rw [hL']
  exact hlink n z' q' w' v' hpos' p P (T (n*2)) (S (n*2)) hrun

end Lumii.Driver
