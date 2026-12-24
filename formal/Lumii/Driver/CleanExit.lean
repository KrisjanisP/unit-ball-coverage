import Lumii.MachineCircles

/-! At the planar deadline, the caller can read the answer and reclaim all tapes. -/

namespace Lumii.Driver
open Lumii.PlaneCut Lumii.PlaneCut.Ram Lumii.SphereChart
open Input Stopped Dfs

/-- The outermost return has no suspended caller, even on an empty block. -/
private theorem grouped_return (D : Block) (hp : Positive D.keys) (u : Fin 15 → ℝ) :
    ∃ (t : ℕ) (v : Fin 15 → ℝ) (a : Answer),
      Dfs.solver.step^[t] (grouped D u) = back (layout program.param.ρ).ret v a [] := by
  obtain ⟨g,leaf,split⟩ := solver_linked
  obtain ⟨v,hv⟩ := grouped_trip g.start program.param.ratio D u
  by_cases hk : D.data.length = 0
  · rw [ite_eq_left hk] at hv
    obtain ⟨t,_,ht,_⟩ := hv
    exact ⟨t,v,(0,0),ht⟩
  · rw [ite_eq_right hk] at hv
    obtain ⟨w,hw⟩ := walk_trip g leaf (Eligible.root program D hp hk) (fun _ => split) 0
      (point D.bound D.bound,(D.data.map Row.outside).sum) []
    obtain ⟨t,_,ht,_⟩ := hv.join hw
    exact ⟨t,w,_,ht⟩

private theorem same_exit {M : Device 15 2} {s : Store 15 2} {i j : ℕ} {a b : Answer}
    (hi : M.output (M.step^[i] s) = some a) (hj : M.output (M.step^[j] s) = some b) :
    M.step^[i] s = M.step^[j] s ∧ a = b := by
  have he : M.step^[i] s = M.step^[j] s := by
    calc
      _ = M.step^[j+i] s := by
        rw [Function.iterate_add_apply,Function.iterate_fixed (Device.output_fixed hi)]
      _ = M.step^[j] s := by
        rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_fixed (Device.output_fixed hj)]
  exact ⟨he,Option.some.inj (hi.symm.trans ((congrArg M.output he).trans hj))⟩

/-- At the deadline the only remaining stack words are the three results. -/
theorem clean_exit {ι : Type} [Fintype ι] (z : ι → Plane) (q w v : ι → ℝ)
    (hp : ∀ i, 0 < q i) (hn : ∀ i, 0 ≤ w i ∧ 0 ≤ v i)
    {L : List Input.Row} (hl : L.Perm (MachineCircles.tape z q w v)) :
    let r := MachineCircles.answer z q w v
    let M := Fast.solver
    let x := M.step^[MachineCircles.clock * (Fintype.card ι + 1)^2] (Store.start L)
    M.rom.length ≤ x.pc ∧ x.data = [r.1 0,r.1 1,r.2] ∧ (∀ i, x.tape i = []) := by
  have hpos : Positive (Fast.block L).keys := by
    rw [(Fast.block_spec Finset.univ z (fun i => Real.sqrt (q i)) w v hl).1]
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact pow_pos (Real.sqrt_pos.mpr (hp i)) _
  obtain ⟨u,p,_,_,hs⟩ := Fast.handoff L
  obtain ⟨t,y,a,ht⟩ := grouped_return _ hpos u
  have he := hs (t+1)
  rw [Function.iterate_succ_apply',ht] at he
  have ho : Fast.solver.output (Fast.solver.step^[t+1+p] (Store.start L)) = some a := by
    rw [he,Fast.solver,Device.prepend_output]
    exact finish_eq solver_linked.1 y a
  have hd := (MachineCircles.deadline_spec z q w v hp hn hl).1 _ le_rfl
  obtain ⟨hx,ha⟩ := same_exit hd ho
  dsimp only
  rw [hx,he,exit_eq solver_linked.1.return_,ha]
  refine ⟨?_,rfl,?_⟩
  · simp only [Fast.solver,Device.prepend,List.length_append,List.length_map,
      Device.moved,back,Scan.mem,le_refl]
  · intro i
    fin_cases i <;> rfl

end Lumii.Driver
