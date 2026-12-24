import Lumii.Localize.Tree
import Lumii.Localize.Sort
import Lumii.Localize.Peel

/-! Stable coordinate passes, closed windows and a symbolic peel on literal stacks. -/

namespace MaxCover.WindowSpec

open Lumii.Driver Lumii.Driver.Build Lumii.Localize

/-- The x pass reverses the rows. The y tie keeps that order, not the input order. -/
theorem stable_xy :
    let L : List (ℝ × ℝ) := [(1,0),(0,0)]
    ordered Prod.fst L = [(0,0),(1,0)] ∧
      ordered Prod.snd (ordered Prod.fst L) = [(0,0),(1,0)] := by
  norm_num [ordered, List.mergeSort.eq_3, List.MergeSort.Internal.splitInTwo, List.merge.eq_3]

/-- Both labels at 1 survive. The row at 1+2 leaves after the first window,
while the rows at 4 and 1+4 occur in both windows. -/
theorem closed_overlap :
    strips Prod.fst ([(1,9),(1,7),(3,0),(4,0),(5,0),(6,0)] : List (ℝ × ℕ)) =
      [[(1,9),(1,7),(3,0),(4,0),(5,0)],[(4,0),(5,0),(6,0)]] := by
  rw [strips, ordered, List.mergeSort_of_pairwise]
  · norm_num [windows, front, rest, List.takeWhile_cons, List.dropWhile_cons]
  · norm_num [List.pairwise_cons]

theorem empty : strips (id : ℝ → ℝ) [] = [] := by
  simp [strips, ordered, windows]

theorem isolated : strips (id : ℝ → ℝ) [10,0,15,5] = [[0],[5],[10],[15]] := by
  norm_num [strips, ordered, List.mergeSort.eq_3, List.MergeSort.Internal.splitInTwo,
    List.merge.eq_3, windows, front, rest, List.takeWhile_cons, List.dropWhile_cons]

/-- The first peel copies 4 and 5, retains 9 as the accumulator and leaves
the residual count and rows immediately above the protected suffix [17,19]. -/
theorem peel_suffix :
    ∃ C : ℕ, (peelCode ℝ (Net.refl ℝ)).Runs
      ⟨[5,9,1,1,3,4,5,6,17,19], [], [], []⟩
      ⟨[5,9,3,4,5,6,17,19], [1,1,3,4,5], [], []⟩ (C * 6) (C * 7 + 2) := by
  obtain ⟨C,h⟩ := peel_run ℝ (Net.refl ℝ)
  refine ⟨C, ?_⟩
  have hr := h id id (Net.Rep.refl id) 1 [1,3,4,5,6] 9 [17,19]
  norm_num [front, rest, List.takeWhile_cons, List.dropWhile_cons, frame, rows, words_real] at hr
  exact hr

end MaxCover.WindowSpec
