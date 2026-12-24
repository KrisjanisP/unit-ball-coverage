import Lumii.Localize.Node
import Lumii.Localize.Peel
import Lumii.Localize.Terminal
import Lumii.Localize.Bounds

/-!
The recursion on the list of coordinates is performed when generating the
program. Runtime loops process the data-dependent number of windows.
-/

open Lumii.Driver Lumii.Driver.Build Lumii.PlaneCut.Ram Lumii.ScoreBound
namespace Lumii.Localize

def treeCode (M : Scan.Machine) (d : ℕ) : List (Fin (d+2)) → Part
  | [] => terminalCode M d
  | j :: J =>
    let A := Winner (d+2)
    nodeCode A (keyNet j) (peelCode A (keyNet j)) (treeCode M d J)

theorem tree_run (d : ℕ) (J : List (Fin (d+2))) :
    Implements d J (treeCode Fast.solver d J) := by
  induction J with
  | nil =>
    obtain ⟨C,h⟩ := terminal_run d
    rw [treeCode]
    refine ⟨C,?_⟩
    intro I p w hw L a s
    refine (h p w hw L a s).mono (Nat.mul_le_mul_left C ?_) le_rfl
    simp [work,leaves,bill]
  | cons j J ih =>
    rw [treeCode]
    exact node_step j J (peel_run (Winner (d+2)) (keyNet j)) ih

theorem tree_bound (d : ℕ) :
    ∃ C : ℕ, ∀ {n : ℕ} (p : Fin n → Point (d+2)) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
      ∀ (a : Winner (d+2)) (s : List ℝ),
        (treeCode Fast.solver d (List.finRange (d+2))).Runs
          (frame a ((List.finRange n).map (input p w)) s)
          (returned (sweep d p w (family p (List.finRange n)) a) s)
          (C * (sorting n + count p)) (C * (n+1) + s.length) := by
  obtain ⟨K,h⟩ := tree_run d (List.finRange (d+2))
  obtain ⟨B,hB,hb⟩ := work_bound (d+2) (by omega)
  refine ⟨K*B,?_⟩
  intro n p w hw a s
  have hr := h p w hw (List.finRange n) a s
  rw [List.length_finRange] at hr
  refine hr.mono ?_ ?_
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (hb p)
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hB)) _

end Lumii.Localize
