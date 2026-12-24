import Lumii.PlaneCut.Ram.Fast.Sort
import Lumii.PlaneCut.Ram.Fast.Collapse
import Lumii.PlaneCut.Ram.Fast.Spec
import Lumii.PlaneCut.Ram.Device.Relocate
import Lumii.PlaneCut.Ram.Dfs.Launch

/-!
The grouping prefix jumps directly to the bounding-square scan,
bypassing the insertion routine.
-/

namespace Lumii.PlaneCut.Ram.Fast
noncomputable section
open Input Rewrite Device Control

def part := sortPart.seq collapsePart
def factor := sortFactor + collapseFactor
def bill (n : ℕ) := (n+1)*(Nat.clog 2 n+1)

theorem group_run (L : List Row) :
    part.Runs ⟨[],flatten rowWords L,[],[]⟩ ⟨[],flatten rowWords (block L).data,[],[]⟩
      (factor * bill L.length) (factor * (L.length+1)) := by
  have h := collapse_run (ordered L)
  have hn : (ordered L).length = L.length := by simp only [ordered,List.length_mergeSort,List.length_map]
  rw [hn] at h
  refine ((sort_run L).join h).mono ?_ ?_
  · rw [factor,Nat.add_mul sortFactor collapseFactor,bill]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left collapseFactor
      (Nat.le_mul_of_pos_right (L.length+1) (Nat.succ_pos _)))
  · rw [factor,Nat.add_mul sortFactor collapseFactor]
    exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

def code := part.code 0 (part.size+87)

theorem prefix_trip (M : Device 15 2) (L : List Row) :
    ∃ u, Trip (M.prepend code).step Store.width (Store.start L)
      (moved code (Dfs.grouped (block L) u)) (factor * bill L.length) (factor * (L.length+1)) := by
  obtain ⟨u,h⟩ := group_run L (M.prepend_fits code) (fun _ => 0)
  have hs : (Store.start L : Scan.Mem) = Scan.mem 0 (fun _ => 0) [] (flatten rowWords L) [] [] := by
    unfold Store.start Scan.mem
    congr 1
    funext j; fin_cases j <;> rfl
  have he : moved code (Dfs.grouped (block L) u) =
      Scan.mem (part.size+87) u [] (flatten rowWords (block L).data) [] [] := by
    unfold moved Dfs.grouped Scan.mem
    rw [show code.length = part.size from part.length ..]
  refine ⟨u,?_⟩
  rw [hs,he]
  exact h

end
end Lumii.PlaneCut.Ram.Fast
