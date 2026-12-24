import Lumii.PlaneCut.Ram.ClosedDepth

/-!
The split is reachable in the actual instruction trace. At the cutoff
itself, the root already takes the split branch and returns to the
child visitor. Count distinct supports after grouping, not input rows.
-/

open Lumii.SphereChart
namespace Lumii.PlaneCut.Ram.Dfs
noncomputable section
open Input Device Stopped Direct

private theorem split_from (D : Block) (hp : Positive D.keys)
    (hm : program.param.ρ ≤ D.data.length) (s : Store 15 2)
    {time space : ℕ} {u : Fin 15 → ℝ}
    (h0 : Control.Trip solver.step Store.width s
      (if D.data.length = 0 then back (layout program.param.ρ).ret u (0,0) []
        else first (layout program.param.ρ).call program.param.ρ D) time space) :
    let l := layout program.param.ρ
    ∃ i j : ℕ, i < j ∧
      (solver.step^[i] s).pc = l.split ∧ (solver.step^[j] s).pc = l.visit := by
  let ρ := program.param.ρ
  let l := layout ρ
  have hr : 1 < ρ := program.param.ratio
  have hk : 1 < D.data.length := hr.trans_le hm
  have hn : 1 ≤ Nat.log ρ D.data.length :=
    (Nat.le_log_iff_pow_le hr (by omega : D.data.length ≠ 0)).mpr (by rw [pow_one]; exact hm)
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.log ρ D.data.length ≠ 0 by omega)
  have ha := Eligible.root program D hp (by omega)
  change Eligible program (Nat.log ρ D.data.length) _ _ _ at ha
  rw [en] at ha
  have hlarge : ¬ (D.data.length:ℝ) ≤ D.data.length/(ρ:ℝ) :=
    not_le_of_gt (div_lt_self (by exact_mod_cast (show 0 < D.data.length by omega))
      (by exact_mod_cast hr))
  obtain ⟨g,_,hs⟩ := solver_linked
  simp only [show D.data.length ≠ 0 by omega,ite_false,first,
    show Nat.log program.param.ρ D.data.length = n+1 from en] at h0
  let c := Cell.save (Trapezoid.square D.bound)
  let a : Answer := (point D.bound D.bound,(D.data.map Row.outside).sum)
  have hd := dispatch_trip g.drive ρ n hr D c D.data.length 0 a []
  rw [ite_eq_right hlarge] at hd
  obtain ⟨i,_,hi,_⟩ := h0.join hd
  obtain ⟨w,t,_,ht,_⟩ := hs n D c D.data.length 0 a [] ha hlarge
  have he : (solver.step^[i] s).pc = l.split := congrArg Store.pc hi
  have hf : (solver.step^[t+i] s).pc = l.visit := by
    rw [Function.iterate_add_apply,hi,ht]; rfl
  refine ⟨i,t+i,?_,he,hf⟩
  have hne : l.split ≠ l.visit := by
    simp only [l,layout,labels]
    omega
  by_contra! h
  rw [show t+i = i by omega,he] at hf
  exact hne hf

theorem root_split (L : List Row) (hp : Positive (Block.ofList L).keys)
    (hm : program.param.ρ ≤ (Block.ofList L).data.length) :
    let l := layout program.param.ρ
    ∃ i j : ℕ, i < j ∧
      (solver.step^[i] (Store.start L)).pc = l.split ∧
      (solver.step^[j] (Store.start L)).pc = l.visit := by
  obtain ⟨v,h⟩ := startup_trip solver_linked.1.start program.param.ratio L
  exact split_from _ hp hm _ h

theorem grouped_split (D : Block) (hp : Positive D.keys) (hm : program.param.ρ ≤ D.data.length)
    (u : Fin 15 → ℝ) :
    let l := layout program.param.ρ
    ∃ i j : ℕ, i < j ∧
      (solver.step^[i] (grouped D u)).pc = l.split ∧
      (solver.step^[j] (grouped D u)).pc = l.visit := by
  obtain ⟨v,h⟩ := grouped_trip solver_linked.1.start program.param.ratio D u
  exact split_from _ hp hm _ h

end
end Lumii.PlaneCut.Ram.Dfs

namespace Lumii.PlaneCut.Ram.Radius
noncomputable section
open Input Device Stopped

theorem root_split {α : Type*} (A : Finset α) (z : α → Plane) (r w v : α → ℝ)
    {L : List Row} (hl : L.Perm (rows A (fun i => (z i,r i)) w v))
    (hp : ∀ i ∈ A, 0 < r i)
    (hm : program.param.ρ ≤ (A.image (fun i => (z i,r i ^ 2))).card) :
    let l := Dfs.layout program.param.ρ
    ∃ i j : ℕ, i < j ∧
      (solver.step^[i] (Store.start L)).pc = 20 + l.split ∧
      (solver.step^[j] (Store.start L)).pc = 20 + l.visit := by
  let k := fun i => (z i,r i ^ 2)
  let D := Block.ofList (L.map square)
  have hkeys : D.keys = A.image k := by
    rw [D.keys_eq.trans (group_keys _)]
    ext u
    simp only [List.mem_toFinset,List.mem_map,hl.mem_iff,rows,Finset.mem_toList,
      Finset.mem_image,square,k]
    aesop
  have hpos : Positive D.keys := by
    rw [hkeys]
    intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    exact pow_pos (hp i hi) _
  have hlen : program.param.ρ ≤ D.data.length := by
    rw [← D.keys_card,hkeys]; exact hm
  obtain ⟨i,j,hij,hi,hj⟩ := Dfs.root_split _ hpos hlen
  obtain ⟨a,_,ha,_⟩ := pass (Dfs.solver.prepend_fits code) L
  have hpc (b : ℕ) : (solver.step^[b+a] (Store.start L)).pc =
      20 + (Dfs.solver.step^[b] (Store.start (L.map square))).pc := by
    rw [Function.iterate_add_apply,solver,ha]
    exact congrArg Store.pc (Dfs.solver.prepend_iterate code (Store.start (L.map square)) b)
  exact ⟨i+a,j+a,Nat.add_lt_add_right hij _,
    (hpc i).trans (congrArg (20+·) hi),(hpc j).trans (congrArg (20+·) hj)⟩

end
end Lumii.PlaneCut.Ram.Radius
