import Lumii.PlaneCut.Reduce.Rows
import Lumii.PlaneCut.Reduce.Volume

/-!
Count the binomial summands evaluated in both branches of every paired
choice, threading the count through merge and shortening. Requests appear
only in the proof of the bound, not in the evaluator.
-/

namespace Lumii.PlaneCut.Reduce
noncomputable section
open scoped Classical

variable {K : Type}

theorem adjacent_le (L : List K) : (adjacent L).length ≤ L.length := by
  induction L using adjacent.induct with
  | case1 x y L ih => simp only [adjacent,List.length_cons]; omega
  | case2 L h => cases L with
    | nil => simp [adjacent]
    | cons x L => cases L <;> simp_all [adjacent]

namespace Catalogue
variable (C : Catalogue K)

def meteredHalf (L : List K) :=
  countedRetain L.length (C.masks L) (adjacent L) 0

theorem meteredHalf_spec (L : List K) :
    (C.meteredHalf L).1 = C.halver.half L ∧ ((C.meteredHalf L).2 : ℝ) ≤ C.volume 2 L := by
  obtain ⟨eq,h⟩ := countedRetain_spec L.length (C.masks L) (adjacent L) 0
  refine ⟨eq,?_⟩
  have hl := adjacent_le L
  have h' : (C.meteredHalf L).2 ≤ (1 + (C.masks L).card) * (1 + L.length)^2 := by
    rw [sq,← mul_assoc]
    exact h.trans (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
  unfold volume
  exact_mod_cast h'

def meteredMerge (b : ℕ) : ℕ → List K → List K × ℕ
  | 0, L => (L,0)
  | h+1, L => if h < b then (L,0) else
      let a := meteredMerge b h (L.take (2^h))
      let d := meteredMerge b h (L.drop (2^h))
      let r := C.meteredHalf (a.1 ++ d.1)
      (r.1,a.2+d.2+r.2)

def meteredTrim (a : ℕ) : ℕ → List K → List K × ℕ
  | 0, L => (L,0)
  | h+1, L => if h < a then (L,0) else
      let t := C.meteredHalf L
      let r := meteredTrim a h t.1
      (r.1,t.2+r.2)

theorem meteredMerge_spec (b h : ℕ) (L : List K) :
    (C.meteredMerge b h L).1 = C.halver.merge b h L ∧
      ((C.meteredMerge b h L).2 : ℝ) ≤
        ((C.halver.mergeInputs b h L).map (C.volume 2)).sum := by
  induction h generalizing L with
  | zero => simp [meteredMerge,Halver.merge,Halver.mergeInputs]
  | succ h ih =>
    by_cases hn : h < b
    · simp [meteredMerge,Halver.merge,Halver.mergeInputs,hn]
    have a := ih (L.take (2^h))
    have d := ih (L.drop (2^h))
    simp only [meteredMerge, Halver.merge, Halver.mergeInputs, hn, ite_false, a.1, d.1,
      Nat.cast_add, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero]
    exact ⟨(C.meteredHalf_spec _).1,add_le_add (add_le_add a.2 d.2) (C.meteredHalf_spec _).2⟩

theorem meteredTrim_spec (a h : ℕ) (L : List K) :
    (C.meteredTrim a h L).1 = C.halver.trim a h L ∧
      ((C.meteredTrim a h L).2 : ℝ) ≤
        ((C.halver.trimInputs a h L).map (C.volume 2)).sum := by
  induction h generalizing L with
  | zero => simp [meteredTrim,Halver.trim,Halver.trimInputs]
  | succ h ih =>
    by_cases hn : h < a
    · simp [meteredTrim,Halver.trim,Halver.trimInputs,hn]
    have t := C.meteredHalf_spec L
    have r := ih (C.halver.half L)
    simp only [meteredTrim,Halver.trim,Halver.trimInputs,hn,ite_false,t.1,
      Nat.cast_add,List.map_cons,List.sum_cons]
    exact ⟨r.1,add_le_add t.2 r.2⟩

def meteredCompress [Listing K] (ρ : ℕ) (F : Finset K) :=
  let H := Nat.clog 2 F.card
  let b := C.mergeExp ρ H
  let s := C.meteredMerge b H (pad F)
  let r := C.meteredTrim (C.rootExp ρ) (min H b) s.1
  (r.1,s.2+r.2)

theorem meteredCompress_spec [Listing K] (ρ : ℕ) (F : Finset K) (hf : F.Nonempty) :
    (C.meteredCompress ρ F).1 = C.compress ρ F ∧
      ((C.meteredCompress ρ F).2 : ℝ) ≤ C.total ρ 2 F := by
  let H := Nat.clog 2 F.card
  let b := C.mergeExp ρ H
  have s := C.meteredMerge_spec b H (pad F)
  have r := C.meteredTrim_spec (C.rootExp ρ) (min H b) (C.halver.merge b H (pad F))
  simp only [meteredCompress,total,requests,ite_eq_left hf,Nat.cast_add,List.map_append,
    List.sum_append,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero]
  rw [s.1]
  refine ⟨r.1,(add_le_add s.2 r.2).trans (le_add_of_nonneg_right ?_)⟩
  unfold volume
  positivity

end Catalogue
end
end Lumii.PlaneCut.Reduce
