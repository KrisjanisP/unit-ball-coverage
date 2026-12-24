import Lumii.PlaneCut.Ram.TapeSort.Half
import Lumii.PlaneCut.Ram.TapeSort.Merge
import Lumii.PlaneCut.Ram.TapeSort.Order
import Lumii.PlaneCut.Ram.Part

/-!
One finite ROM sorts arbitrarily long runs. Equality is to Lean's
`List.mergeSort`, including the order of records with equal timestamps.
Counters separate the current run from the four arbitrary caller tails.
-/

namespace Lumii.PlaneCut.Ram.TapeSort
noncomputable section
open Rewrite Input
open List.MergeSort.Internal (splitInTwo splitInTwo_fst splitInTwo_snd)

variable {α : Type} {p : E} {f : α → Fin 6 → ℝ} {le : α → α → Bool}

private theorem combine (hp : Computes p f le) (X Y : List α) (s L A S : List ℝ) :
    Run p .ret (stack ((1+1)::(X.length:ℝ)::(Y.length:ℝ)::s)
        (flatten f X ++ (flatten f Y ++ L)) A S)
      .ret (stack s (flatten f (X.merge Y le) ++ L) A S)
      (4*X.length+4*(X.length+Y.length)+6)
      (6+6*(X.length+Y.length)+s.length+L.length+A.length+S.length) := by
  let R := flatten f Y ++ L
  let d := ((X.length:ℝ)+Y.length)::0::s
  let c := (X.length:ℝ)::(Y.length:ℝ)::d
  have h₀ := after_left p X.length Y.length s (flatten f X ++ R) A S
  have h₁ := spill_run p f X ((X.length:ℝ)::c) R A S
  have h₂ := invert_run p f X.reverse c R A S
  rw [List.reverse_reverse,List.length_reverse] at h₂
  have h₃ := merge_run hp X Y d L A S
  have h₄ := unpack_run p f (X.merge Y le).reverse 0 s L A S
  rw [List.reverse_reverse,List.length_reverse,List.length_merge,Nat.cast_add,
    ite_eq_left le_rfl] at h₄
  refine ((((h₀.join h₁).join h₂).join h₃).join h₄).mono (by omega) ?_
  simp only [c,d,R,List.length_cons,List.length_append,flatten_length,max_le_iff]
  omega

private theorem descend (hp : Computes p f le) {X Y : List α}
    (hl : Y.length ≤ X.length) (hu : X.length ≤ Y.length+1) (hy : 0 < Y.length)
    (hx : Sorts p f le X) (hr : Sorts p f le Y) (s L A S : List ℝ) :
    Run p .enter (stack (((X++Y).length:ℝ)::s) (flatten f (X++Y) ++ L) A S)
      .ret (stack s (flatten f ((X.mergeSort le).merge (Y.mergeSort le) le) ++ L) A S)
      (bill (X++Y).length) (6+10*(X++Y).length+s.length+L.length+A.length+S.length) := by
  have ha := halves hl hu hy hx hr s L A S
  have hb := combine hp (X.mergeSort le) (Y.mergeSort le) s L A S
  rw [List.length_mergeSort,List.length_mergeSort] at hb
  rw [List.length_append]
  have ht := bill_split hl hu hy
  exact (ha.join hb).mono (by omega) (by omega)

theorem sorts (hp : Computes p f le) (X : List α) : Sorts p f le X := by
  induction X, le using List.mergeSort.induct with
  | case1 le => exact small_sorts _ _ _ _ (by simp)
  | case2 le x => exact small_sorts _ _ _ _ (by simp)
  | case3 a b xs le H _ _ ihl ihr =>
    have h₁ := H.1.2
    have h₂ := H.2.2
    have he : H.1.1 ++ H.2.1 = a::b::xs := by
      unfold H
      rw [splitInTwo_fst,splitInTwo_snd]
      exact List.take_append_drop ..
    simp only [List.length_cons] at h₁ h₂
    intro s L A S
    have h := descend hp (X := H.1.1) (Y := H.2.1) (by omega) (by omega) (by omega)
      (ihl hp) (ihr hp) s L A S
    rw [he] at h
    rw [List.mergeSort.eq_3]
    exact h

def part (p : E) := Part.localCode (rules p) labels

theorem sort_run (hp : Computes p f le) (X : List α) (s L A S : List ℝ) :
    (part p).Runs (stack ((X.length:ℝ)::0::s) (flatten f X ++ L) A S)
      (stack s (flatten f (X.mergeSort le) ++ L) A S)
      ((part p).size * (bill X.length+1))
      (27+10*X.length+s.length+L.length+A.length+S.length+(part p).size) := by
  have h := sorts hp X (0::s) L A S
  have hr := finish_run p s (flatten f (X.mergeSort le) ++ L) A S
  have hd : ∀ l, live l → l ∈ labels := by
    intro l; cases l <;> unfold live labels <;> decide
  have he := Part.local_run (i := .enter) (I := labels.tail) hd (by decide) (h.join hr)
  refine he.mono le_rfl ?_
  change 20+_+(part p).size ≤ _
  simp only [List.length_cons,List.length_append,flatten_length,List.length_mergeSort]
  omega

theorem keys_run (D : Block) (s L A S : List ℝ) :
    (part keyCmp).Runs
      (stack ((D.data.length:ℝ)::0::s) (flatten key6 (D.data.map Row.key) ++ L) A S)
      (stack s (flatten key6 (Listing.enumerate D.keys) ++ L) A S)
      ((part keyCmp).size * (bill D.data.length+1))
      (27+10*D.data.length+s.length+L.length+A.length+S.length+(part keyCmp).size) := by
  simpa only [keys_eq,List.length_map] using sort_run key_computes (D.data.map Row.key) s L A S

theorem events_run (X : List (ℝ × Row)) (s L A S : List ℝ) :
    (part eventCmp).Runs (stack ((X.length:ℝ)::0::s) (flatten event6 X ++ L) A S)
      (stack s (flatten event6 (Sort.run Sweep.timeLE X).1 ++ L) A S)
      ((part eventCmp).size * (bill X.length+1))
      (27+10*X.length+s.length+L.length+A.length+S.length+(part eventCmp).size) := by
  rw [(Sort.run_spec ..).1]
  exact sort_run event_computes X s L A S

end
end Lumii.PlaneCut.Ram.TapeSort
