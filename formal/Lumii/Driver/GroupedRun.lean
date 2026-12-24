import Lumii.Driver.CircleOracle

/-! Clean planar runs charged by the number of distinct circles. -/

namespace Lumii.Driver

open Lumii.PlaneCut Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite
  Lumii.PlaneCut.Ram.Scan Lumii.SphereChart

variable {I : Type} [Fintype I] (z : I → Plane)

/-- The solver has already halted at the distinct-support deadline, so the
clean exit at the quadratic deadline describes the same store. -/
theorem grouped_run (q w v : I → ℝ) (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 ≤ w i ∧ 0 ≤ v i)
    {L : List Input.Row} (hl : L.Perm (MachineCircles.tape z q w v)) :
    RunsOn (close (call Fast.solver)) ⟨[],rows L,[],[]⟩
      ⟨words (MachineCircles.answer z q w v),[],[],[]⟩
      (MachineCircles.cost z q + 31) (Fast.words * (Fintype.card I + 1) + 31) := by
  obtain ⟨t,ht,ho,hwidth⟩ := (MachineCircles.run_spec z q w v hq hw).2.2 hl
  have hfixed := Device.output_fixed (ho _ ht)
  have he := clean_exit z q w v hq hw hl
  dsimp only at he
  rw [← Nat.sub_add_cancel (MachineCircles.cost_le z q), Function.iterate_add_apply,
    Function.iterate_fixed hfixed] at he
  have h := invoke_run Fast.solver L (MachineCircles.answer z q w v)
    (MachineCircles.cost z q) (Fast.words * (Fintype.card I + 1)) [] he hwidth
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at h
  exact close_run h

/-- Ordinary positive radii, with both weights counted on a boundary.
One point and score work for every ordering, including the empty tape. -/
theorem grouped_machine (r w v : I → ℝ) (hr : ∀ i, 0 < r i) (hw : ∀ i, 0 ≤ w i ∧ 0 ≤ v i) :
    let m := Fintype.card I
    let k := (Finset.univ.image (fun i => (z i,r i))).card
    let depth := fun x => ∑ i, if dist x (z i) < r i then w i
      else if dist x (z i) = r i then w i + v i else v i
    ∃ (x : Plane) (s : ℝ), s = depth x ∧ (∀ y, depth y ≤ s) ∧
      ∀ L : List Input.Row, L.Perm (Input.rows Finset.univ (fun i => (z i,r i)) w v) →
        RunsOn (close (call Fast.solver)) ⟨[],rows L,[],[]⟩ ⟨words (x,s),[],[],[]⟩
          (Fast.factor * Fast.bill m + Dfs.clock * (k+1)^2 + 31) (Fast.words * (m+1) + 31) := by
  let q := fun i => r i ^ 2
  have hq : ∀ i, 0 < q i := fun i => pow_pos (hr i) _
  have hd (x : Plane) :
      Radius.depth Finset.univ z r w v x = CapTransfer.circleScore z q w v x :=
    Radius.depth_eq Finset.univ z r w v (fun i _ => hr i) x
  obtain ⟨he,hmax⟩ := MachineCircles.answer_spec z q w v hq hw
  refine ⟨MachineCircles.solve z q w v,(MachineCircles.answer z q w v).2,
    he.trans (hd _).symm,fun y => (hd y).trans_le (hmax y),?_⟩
  intro L hl
  have ht : L.Perm (MachineCircles.tape z q w v) := by
    simpa only [MachineCircles.tape, q, Real.sqrt_sq (hr _).le] using hl
  have h := grouped_run z q w v hq hw ht
  rw [MachineCircles.cost, Fast.support_count Finset.univ z r (fun i _ => hr i)] at h
  simpa only [MachineCircles.solve, Prod.mk.eta] using h

end Lumii.Driver
