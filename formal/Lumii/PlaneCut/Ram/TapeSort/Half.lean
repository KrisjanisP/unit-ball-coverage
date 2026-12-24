import Lumii.PlaneCut.Ram.TapeSort.Split
import Lumii.PlaneCut.Ram.TapeSort.Frame
import Lumii.PlaneCut.Ram.TapeSort.Move

/-!
Both calls are framed above the same arbitrary suffix. Sorting the right
half first costs a three-word continuation while the left half is parked;
sorting the left half costs the same while the right half sits on tape 0.
-/

namespace Lumii.PlaneCut.Ram.TapeSort
noncomputable section
open Rewrite

variable {α : Type} {p : E} {f : α → Fin 6 → ℝ} {le : α → α → Bool}

def Sorts (p : E) (f : α → Fin 6 → ℝ) (le : α → α → Bool) (X : List α) :=
  ∀ s L A S : List ℝ,
    Run p .enter (stack ((X.length:ℝ)::s) (flatten f X ++ L) A S)
      .ret (stack s (flatten f (X.mergeSort le) ++ L) A S)
      (bill X.length) (6+10*X.length+s.length+L.length+A.length+S.length)

theorem small_sorts (p : E) (f : α → Fin 6 → ℝ) (le : α → α → Bool)
    (X : List α) (h : X.length ≤ 1) : Sorts p f le X := by
  have he : X.mergeSort le = X := by
    rcases X with _ | ⟨x, _ | ⟨y,Y⟩⟩
    · rw [List.mergeSort.eq_1]
    · rw [List.mergeSort.eq_2]
    · simp at h
  intro s L A S
  rw [he]
  refine (short_run p X.length h s (flatten f X ++ L) A S).mono ?_ ?_
  · unfold bill; omega
  · rw [List.length_append,flatten_length]; omega

theorem halves {X Y : List α} (hl : Y.length ≤ X.length) (hu : X.length ≤ Y.length+1)
    (hy : 0 < Y.length) (hx : Sorts p f le X) (hr : Sorts p f le Y)
    (s L A S : List ℝ) :
    Run p .enter (stack (((X.length+Y.length:ℕ):ℝ)::s) (flatten f (X++Y) ++ L) A S)
      .ret (stack ((1+1)::(X.length:ℝ)::(Y.length:ℝ)::s)
        (flatten f (X.mergeSort le) ++ (flatten f (Y.mergeSort le) ++ L)) A S)
      (bill X.length + bill Y.length + 4*X.length + 6)
      (6+10*(X.length+Y.length)+s.length+L.length+A.length+S.length) := by
  let R := flatten f (Y.mergeSort le) ++ L
  let d := (X.length:ℝ)::(Y.length:ℝ)::s
  let B := flatten f X.reverse ++ S
  have h₀ := enter_split p (X.length+Y.length) (by omega) s (flatten f (X++Y) ++ L) A S
  have h₁ := split_run p f X Y hl hu s L A S
  have h₂ := hr (1::d) L A B
  have h₃ := after_right p X.length Y.length s R A B
  have h₄ := unpack_run p f X.reverse 1 d R A S
  rw [List.length_reverse,List.reverse_reverse,ite_eq_right (not_le.mpr one_pos)] at h₄
  have h₅ := enter_left p X.length Y.length s (flatten f X ++ R) A S
  have h₆ := hx ((1+1)::d) R A S
  refine ((((((h₀.join h₁).join h₂).join h₃).join h₄).join h₅).join h₆).mono (by omega) ?_
  simp only [R,d,B,List.length_cons,List.length_append,flatten_length,List.length_mergeSort,
    List.length_reverse,max_le_iff]
  omega

end
end Lumii.PlaneCut.Ram.TapeSort
