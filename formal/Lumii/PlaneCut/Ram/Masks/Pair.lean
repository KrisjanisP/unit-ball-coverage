import Lumii.PlaneCut.Ram.Masks.Code

/-! Prepending a pair updates the three nonconstant words of a mask record. -/

namespace Lumii.PlaneCut.Ram.Masks
noncomputable section
open scoped Classical
open Input Rewrite Reduce

private theorem adjacent_slots (R : Halve.Pairs) : adjacent (slots R) = R := by
  induction R with
  | nil => rfl
  | cons q R ih =>
    rcases q with ⟨a,b⟩
    change (a,b) :: adjacent (slots R) = _
    rw [ih]

private theorem filter_contains (p : Key → Bool) (L : List Key) (k : Key)
    (hk : k ∈ L) : (L.filter p).contains k = p k :=
  Bool.eq_iff_iff.mpr (by simp [List.mem_filter,hk])

private theorem words_congr (x y : List Key) (R : Halve.Pairs)
    (h : ∀ k ∈ slots R, x.contains k = y.contains k) :
    Halve.radix x R = Halve.radix y R ∧
      (Table.listMixed R x : ℝ) = Table.listMixed R y := by
  induction R with
  | nil => exact ⟨rfl,rfl⟩
  | cons q R ih =>
    rcases q with ⟨a,b⟩
    have ha := h a (show a ∈ a :: b :: slots R by simp)
    have hb := h b (show b ∈ a :: b :: slots R by simp)
    have hd : Halve.diff (a,b) x = Halve.diff (a,b) y := by
      simp only [Halve.diff,ha,hb]
    obtain ⟨hr,hm⟩ := ih fun k hk =>
      h k (show k ∈ a :: b :: slots R from
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))
    constructor
    · rw [Halve.radix,Halve.radix,hd,hr]
    · rw [sub_eq_iff_eq_add.mp (Halve.mixed_eq (a,b) R x),
        sub_eq_iff_eq_add.mp (Halve.mixed_eq (a,b) R y),hd,hm]

def partialRow (p : Key → Bool) (R : Halve.Pairs) : Fin 4 → ℝ :=
  record (slots R) ((slots R).filter p)

theorem partial_nil (p : Key → Bool) : List.ofFn (partialRow p []) = [0,0,0,0] := by
  change [code [] [], Halve.radix [] [], (Table.listMixed [] ([] : List Key) : ℝ), 0] = _
  norm_num [code,binary,Halve.radix,Table.listMixed]

theorem partial_cons (p : Key → Bool) (a b : Key) (R : Halve.Pairs) :
    let v := partialRow p R
    let x := flag (p a)
    let y := flag (p b)
    let d := x-y
    List.ofFn (partialRow p ((a,b)::R)) = [(x+(y+v 0)/2)/2,(1+d+v 1)/4,v 2+d*d,0] := by
  let s := (slots ((a,b)::R)).filter p
  let t := (slots R).filter p
  have hd : Halve.diff (a,b) s = flag (p a) - flag (p b) := by
    have ha : s.contains a = p a :=
      filter_contains p _ a (show a ∈ a :: b :: slots R by simp)
    have hb : s.contains b = p b :=
      filter_contains p _ b (show b ∈ a :: b :: slots R by simp)
    simp only [Halve.diff,flag,ha,hb]
  obtain ⟨hr,hm⟩ := words_congr s t R fun k hk =>
    (filter_contains p (slots ((a,b)::R)) k (show k ∈ a :: b :: slots R from
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))).trans
      (filter_contains p (slots R) k hk).symm
  simp only [partialRow,record,code_filter,adjacent_slots]
  change [binary p (a :: b :: slots R), Halve.radix s ((a,b)::R),
      (Table.listMixed ((a,b)::R) s : ℝ),0] =
    [(flag (p a)+(flag (p b)+binary p (slots R))/2)/2,
      (1+(flag (p a)-flag (p b))+Halve.radix t R)/4,
      (Table.listMixed R t : ℝ)+(flag (p a)-flag (p b))*(flag (p a)-flag (p b)),0]
  rw [Halve.radix,sub_eq_iff_eq_add.mp (Halve.mixed_eq (a,b) R s),hd,hr,hm]
  rfl

end
end Lumii.PlaneCut.Ram.Masks
