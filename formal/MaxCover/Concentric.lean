import Lumii.PlaneCut.Ram.Fast

/-!
The two radius-two rows need not be adjacent. They share their centre
with a third row, but not its radius. The maximum is an entire rim.
The same point on that rim must be returned for every permutation.
-/

open Lumii.SphereChart Lumii.PlaneCut Lumii.PlaneCut.Ram
namespace MaxCover.Concentric
noncomputable section

def r : Fin 3 → ℝ := ![2,3,2]
def w : Fin 3 → ℝ := ![2,9,4]
def v : Fin 3 → ℝ := ![0,10,5]
def tape := Input.rows Finset.univ (fun i => (0,r i)) w v
def score := Radius.depth Finset.univ (fun _ => 0) r w v

private theorem depth (x : Plane) :
    score x = if dist x 0 = 3 then 24 else if dist x 0 > 3 then 15
      else if dist x 0 = 2 then 20 else if dist x 0 < 2 then 15 else 14 := by
  simp only [score,Radius.depth,Fin.sum_univ_succ]
  norm_num [r,w,v]
  split_ifs <;> first | norm_num; done | linarith | grind

theorem outer_rim :
    ∃ x : Plane, dist x 0 = 3 ∧ ∀ {L : List Input.Row}, L.Perm tape →
      (Fast.block L).data.length = 2 ∧
      ∃ t, ∀ j ≥ t, Fast.solver.output (Fast.solver.step^[j] (Store.start L)) = some (x,24) := by
  have hr (i : Fin 3) : 0 < r i := by fin_cases i <;> norm_num [r]
  have hn (i : Fin 3) : 0 ≤ w i ∧ 0 ≤ v i := by fin_cases i <;> norm_num [w,v]
  obtain ⟨x,hx,hs⟩ := Fast.indexed Finset.univ (fun _ => 0) r w v (fun i _ => hr i)
    (fun i _ => hn i)
  have hpt : dist (point 3 0) 0 = 3 := by
    rw [dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)).mp
    norm_num [norm_sq_plane,point]
  have h : score (point 3 0) ≤ score x := hx _
  rw [depth,hpt,ite_eq_left rfl,depth] at h
  have hd : dist x 0 = 3 := by split_ifs at h <;> first | assumption | norm_num at h
  refine ⟨x,hd,?_⟩
  intro L hl
  constructor
  · rw [← (Fast.block L).keys_card,
      (Fast.block_spec Finset.univ (fun _ => 0) r w v hl).1,
      show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide]
    norm_num [r,Finset.card_insert_of_notMem]
  · obtain ⟨t,_,ho,_⟩ := hs hl
    have he : score x = 24 := by rw [depth,ite_eq_left hd]
    unfold score at he
    rw [he] at ho
    exact ⟨t,ho⟩

end
end MaxCover.Concentric
