import Lumii.PlaneCut.Reduce.Catalogue
import Lumii.PlaneCut.Reduce.Pascal
import Lumii.PlaneCut.Reduce.Tail

/-!
Freeze the input masks for a whole halving step. The two possible
survivors of a pair give opposite increments of the signed discrepancy
`2 * retained hits - original hits`. Try both moves using binomial sums,
breaking ties in favour of the first position.
-/

namespace Lumii.PlaneCut.Reduce
noncomputable section
open scoped Classical

variable {K : Type*}

def estimate (l : ℕ) (M : Finset (Set K)) (P : List (K × K)) (d : Set K → ℝ) : ℝ :=
  ∑ U ∈ M, pascal l (mixed P U) (d U)

private theorem single_average (l : ℕ) (p : K × K) (P : List (K × K))
    (U : Set K) (d : ℝ) :
    (pascal l (mixed P U) (d + swing p U) + pascal l (mixed P U) (d - swing p U)) / 2 =
      pascal l (mixed (p :: P) U) d := by
  have hs : swing p U = 0 ∨ swing p U = 1 ∨ swing p U = -1 := by
    unfold swing mark
    split_ifs <;> norm_num
  have hm : mixed (p :: P) U = if swing p U ≠ 0 then mixed P U + 1 else mixed P U := by
    by_cases h : swing p U ≠ 0 <;> simp [mixed, h]
  rw [hm]
  simp only [pascal_eq]
  rcases hs with h | h | h
  · simp [h]
  · simp [h, bad]
  · simp [h, bad, sub_eq_add_neg]
    rw [add_comm]

theorem estimate_average (l : ℕ) (M : Finset (Set K)) (p : K × K)
    (P : List (K × K)) (d : Set K → ℝ) :
    (estimate l M P (d + swing p) + estimate l M P (d - swing p)) / 2 =
      estimate l M (p :: P) d := by
  simp only [estimate, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun U _ => single_average l p P U (d U)

def retain (l : ℕ) (M : Finset (Set K)) : List (K × K) → (Set K → ℝ) → List K
  | [], _ => []
  | p :: P, d =>
    if estimate l M P (d + swing p) ≤ estimate l M P (d - swing p) then
      p.1 :: retain l M P (d + swing p)
    else p.2 :: retain l M P (d - swing p)

private theorem hits_cons (x : K) (L : List K) (U : Set K) :
    hits (x :: L) U = mark U x + hits L U := by simp [hits]

theorem retain_spec (l : ℕ) (M : Finset (Set K)) (P : List (K × K)) (d : Set K → ℝ) :
    let R := retain l M P d
    R.Sublist (slots P) ∧ R.length = P.length ∧
      ∀ U ∈ M, fail l (d U + 2 * hits R U - hits (slots P) U) ≤ estimate l M P d := by
  induction P generalizing d with
  | nil =>
    simp only [retain, slots, List.flatMap_nil, List.Sublist.refl, hits, List.map_nil,
      List.sum_nil, mul_zero, add_zero, sub_zero, estimate, mixed, List.filter_nil,
      List.length_nil, pascal_eq, bad, true_and]
    intro U hU
    exact Finset.single_le_sum (f := fun V => fail l (d V))
      (fun V _ => by unfold fail; split <;> norm_num) hU
  | cons p P ih =>
    have hav := estimate_average l M p P d
    have hs : slots (p :: P) = p.1 :: p.2 :: slots P := rfl
    rw [retain, hs]
    split
    · rename_i h
      obtain ⟨sub, len, bound⟩ := ih (d + swing p)
      refine ⟨(sub.cons p.2).cons_cons p.1, by simp only [List.length_cons, len], ?_⟩
      intro U hU
      refine le_trans ?_ (show estimate l M P (d + swing p) ≤ estimate l M (p :: P) d by linarith)
      refine le_trans ?_ (bound U hU)
      apply le_of_eq
      congr 1
      simp only [hits_cons, Pi.add_apply, swing]
      ring
    · rename_i h
      obtain ⟨sub, len, bound⟩ := ih (d - swing p)
      refine ⟨(sub.cons_cons p.2).cons p.1, by simp only [List.length_cons, len], ?_⟩
      intro U hU
      refine le_trans ?_ (show estimate l M P (d - swing p) ≤ estimate l M (p :: P) d by linarith)
      refine le_trans ?_ (bound U hU)
      apply le_of_eq
      congr 1
      simp only [hits_cons, Pi.sub_apply, swing]
      ring

def adjacent : List K → List (K × K)
  | x :: y :: L => (x,y) :: adjacent L
  | _ => []

theorem adjacent_spec (L : List K) (m : ℕ) (h : L.length = 2*m) :
    slots (adjacent L) = L ∧ (adjacent L).length = m := by
  induction m generalizing L with
  | zero =>
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst L
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    match L with
    | [] => simp at h
    | [x] => simp only [List.length_cons, List.length_nil] at h; omega
    | x :: y :: L =>
      simp only [List.length_cons] at h
      obtain ⟨hs, hp⟩ := ih L (by omega)
      change x :: y :: slots (adjacent L) = _ ∧ (adjacent L).length + 1 = _
      rw [hs, hp]
      exact ⟨rfl, rfl⟩

theorem Catalogue.initial_lt (C : Catalogue K) (L : List K) (hl : C.limit ≤ L.length)
    (P : List (K × K)) (hp : L.length = 2*P.length) :
    estimate L.length (C.masks L) P 0 < 1 := by
  have pos := C.limit_pos.trans_le hl
  have size : ((C.masks L).card : ℝ) ≤ C.A * (1 + (L.length : ℝ))^C.h := by
    exact_mod_cast C.size L
  unfold estimate
  calc
    _ ≤ ∑ _ ∈ C.masks L, 2 * Real.exp (-Real.sqrt L.length) := by
      refine Finset.sum_le_sum fun U _ => ?_
      rw [pascal_eq, Pi.zero_apply]
      apply bad_zero_le pos
      exact (Nat.mul_le_mul_left 2 (List.length_filter_le _ P)).trans_eq hp.symm
    _ = ((C.masks L).card : ℝ) * (2 * Real.exp (-Real.sqrt L.length)) := by simp
    _ < _ := (mul_le_mul_of_nonneg_right size (by positivity)).trans_lt (cutoff_bound hl)

def Catalogue.halve (C : Catalogue K) (L : List K) :=
  retain L.length (C.masks L) (adjacent L) 0

theorem Catalogue.halve_spec (C : Catalogue K) (L : List K) (m : ℕ)
    (hl : L.length = 2*m) (hc : C.limit ≤ L.length) :
    (C.halve L).Sublist L ∧ (C.halve L).length = m ∧
      ∀ E, C.query E → |freq (C.halve L) E - freq L E| ≤ err L.length := by
  obtain ⟨hs, hp⟩ := adjacent_spec L m hl
  have h := retain_spec L.length (C.masks L) (adjacent L) 0
  rw [hs] at h
  obtain ⟨sub, len, bound⟩ := h
  have len' : (C.halve L).length = m := len.trans hp
  refine ⟨sub, len', ?_⟩
  intro E hE
  obtain ⟨U, hU, he⟩ := C.covers L E hE
  rw [freq_congr (C.halve L) (fun x hx => he x (sub.subset hx)), freq_congr L he]
  have hn := C.limit_pos.trans_le hc
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have eq : freq (C.halve L) U - freq L U =
      (2 * hits (C.halve L) U - hits L U) / L.length := by
    rw [freq, freq, len', hl, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  rw [eq]
  apply err_of_discrepancy hn
  have hu := (bound U hU).trans_lt (C.initial_lt L hc (adjacent L) (by rw [hp, hl]))
  simp only [Pi.zero_apply, zero_add] at hu
  by_contra! hbad
  change fail L.length (2 * hits (C.halve L) U - hits L U) < 1 at hu
  rw [fail, ite_eq_left hbad] at hu
  exact lt_irrefl _ hu

def Catalogue.halver (C : Catalogue K) : Halver C := ⟨C.halve, C.halve_spec⟩

end
end Lumii.PlaneCut.Reduce
