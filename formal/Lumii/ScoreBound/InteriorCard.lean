import Lumii.ScoreBound.Interior

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

theorem interior_card (D m : ℕ) : (interior D m).card = (m - 2) ^ D := by
  rw [← choice_card D (m - 2), ← Finset.card_univ]
  symm
  refine Finset.card_bij
    (fun b _ j => ⟨(b j).val + 1, by have := (b j).isLt; omega⟩) ?_ ?_ ?_
  · intro b _
    simp only [interior, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    have := (b j).isLt
    omega
  · intro a _ b _ h
    funext j
    have hj : (a j).val + 1 = (b j).val + 1 := congrArg Fin.val (congrFun h j)
    exact Fin.ext (by omega)
  · intro c hc
    simp only [interior, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨fun j => ⟨(c j).val - 1, by have := hc j; omega⟩, Finset.mem_univ _, ?_⟩
    funext j
    exact Fin.ext (by have := hc j; dsimp only; omega)

end
end Lumii.ScoreBound
