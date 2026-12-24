import Lumii.Localize.Core
import Lumii.ScoreBound.EverySize

/-!
Worst-case lower bounds under a budget on coverable sets of `D` labels.
Isolated sites supply the linear bound and fill unused positions around
a grid without consuming any of the budget.
-/

open Lumii.ScoreBound Lumii.WeightScript

namespace Lumii.Localize
noncomputable section
open scoped Classical

variable {D N b m r : ℕ}

private theorem pair_dist {x y z : Point D} (hy : dist x y ≤ 1) (hz : dist x z ≤ 1) :
    dist y z ≤ 2 :=
  (dist_triangle_left y z x).trans ((add_le_add hy hz).trans_eq one_add_one_eq_two)

private theorem count_le_of_isolated {I : Type} [Fintype I] (hD : 2 ≤ D)
    (p : I → Point D) (s : Finset I)
    (hfar : ∀ i ∉ s, ∀ j, j ≠ i → 2 < dist (p j) (p i)) :
    count p ≤ s.card ^ D := by
  have hsub : feasible p Finset.univ ⊆ s.powersetCard D := by
    intro t ht
    obtain ⟨htD,x,hx⟩ := Finset.mem_filter.mp ht
    have hc := (Finset.mem_powersetCard.mp htD).2
    refine Finset.mem_powersetCard.mpr ⟨?_,hc⟩
    intro i hi
    by_contra his
    obtain ⟨j,hj,hne⟩ := Finset.exists_mem_ne (s:=t) (by omega) i
    exact (hfar i his j hne).not_ge (pair_dist (hx j hj) (hx i hi))
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_powersetCard D s).trans_le (Nat.choose_le_pow _ _))

private theorem padded_count (hD : 2 ≤ D) (hm : 0 < m) :
    count (padded (D:=D) (m:=m) (r:=r)) ≤ (2*D*m)^D := by
  have hd : 0 < D := by omega
  let s : Finset (Label D m ⊕ Fin r) := Finset.univ.map Function.Embedding.inl
  have hs : s.card = 2*D*m := by
    simp only [s,Finset.card_map,Finset.card_univ,label_card]
  rw [← hs]
  apply count_le_of_isolated hD padded s
  rintro (i|k) hi
  · exact (hi (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)).elim
  rintro (j|l) hne
  · exact pad_far hd hm j k
  · exact pads_far hd l k (fun h => hne (congrArg Sum.inr h))

private theorem pad_unique (hD : 0 < D) {x : Point D} {i j : Fin N}
    (hi : dist x (pad D i) ≤ 1) (hj : dist x (pad D j) ≤ 1) : i = j := by
  by_contra hne
  exact (pads_far hD i j hne).not_ge (pair_dist hi hj)

private theorem pad_bound (hD : 0 < D) (F : Finset (Score (Fin N)))
    (hf : ∀ f ∈ F, Preserves f) (he : Exact (captured (pad D)) F) : N ≤ F.card := by
  have hmax : ∀ x : Point D, (captured (pad D (r:=N)) x).card ≤ 1 := by
    intro x
    exact Finset.card_le_one.mpr fun _ hi _ hj =>
      pad_unique hD ((mem_captured ..).mp hi) ((mem_captured ..).mp hj)
  have hreal : ∀ i : Fin N, ∃ x, captured (pad D) x = {i} := by
    intro i
    have hi : i ∈ captured (pad D) (pad D i) := by simp
    exact ⟨pad D i,Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hi,fun j hj => Finset.card_le_one.mp (hmax _) j hj i hi⟩⟩
  simpa only [Fintype.card_fin] using
    count_forms (captured (pad D)) (fun i : Fin N => {i}) 1 Finset.singleton_injective
      hreal Finset.card_singleton hmax F hf he

/-- The sparse extreme: every singleton is attainable, no pair is, and
the optimum already needs one score per label. -/
theorem isolated_bound (D N : ℕ) (hD : 2 ≤ D) :
    let p : Fin N → Point D := pad D
    Function.Injective p ∧ (∀ i j, ∃ t : ℚ, p i j = (t:ℝ)) ∧
      (∀ x, (captured p x).card ≤ 1) ∧ count p = 0 ∧
      ∀ F : Finset (Score (Fin N)), (∀ f ∈ F, Preserves f) → Exact (captured p) F →
        N ≤ F.card := by
  have hd : 0 < D := by omega
  refine ⟨?_,fun i j => padded_rational (m:=1) (Sum.inr i) j,?_,?_,pad_bound hd⟩
  · intro i j hij
    exact pad_unique hd (x:=pad D i) (by simp) (by rw [← hij]; simp)
  · intro x
    exact Finset.card_le_one.mpr fun _ hi _ hj =>
      pad_unique hd ((mem_captured ..).mp hi) ((mem_captured ..).mp hj)
  · have hzero := count_le_of_isolated hD (pad D (r:=N)) ∅
      (fun i _ j hne => pads_far hd j i hne)
    rw [Finset.card_empty,Nat.zero_pow hd] at hzero
    exact Nat.eq_zero_of_le_zero hzero

/- Every grid meeting the power budget fits in `N` slots. Thus the successor
of the greatest admissible size fails the power test even at the search cap. -/
private theorem grid_size (hD : 0 < D) (hN : 0 < N) (hb : b ≤ N.choose D)
    (hmin : (2*D)^D ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2*D*m ≤ N ∧ (2*D*m)^D ≤ b ∧ b < (4*D)^D*m^D := by
  let P := fun k : ℕ => (2*D*k)^D ≤ b
  have hfit : ∀ k, P k → 2*D*k ≤ N := fun _ hk =>
    (Nat.pow_le_pow_iff_left hD.ne').mp (hk.trans (hb.trans (Nat.choose_le_pow N D)))
  have h1 : P 1 := by simpa only [P,mul_one] using hmin
  let m := Nat.findGreatest P N
  have hm : 1 ≤ m := Nat.le_findGreatest hN h1
  have hp : P m := Nat.findGreatest_spec hN h1
  refine ⟨m,hm,hfit m hp,hp,?_⟩
  have hnext : b < (2*D*(m+1))^D := by
    apply Nat.not_le.mp
    intro hk
    have hcap : m+1 ≤ N := (Nat.le_mul_of_pos_left _ (by positivity)).trans (hfit _ hk)
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) hcap hk
  have hstep : 2*D*(m+1) ≤ 4*D*m := by
    calc
      2*D*(m+1) ≤ 2*D*(2*m) := Nat.mul_le_mul_left _ (by omega)
      _ = 4*D*m := by ring
  rw [← Nat.mul_pow]
  exact hnext.trans_le (Nat.pow_le_pow_left hstep D)

/-- For every size and budget there are distinct rational sites within budget
requiring at least `(N+b)/C` fixed scores, even just for weights 1 and 2. -/
theorem budget_lower (D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℕ, 0 < C ∧ ∀ N b : ℕ, 0 < N → b ≤ N.choose D →
      ∃ (I : Type) (_ : Fintype I) (p : I → Point D),
        Fintype.card I = N ∧ Function.Injective p ∧ (∀ i j, ∃ t : ℚ, p i j = (t:ℝ)) ∧
        count p ≤ b ∧
        ∀ F : Finset (Score I), (∀ f ∈ F, Preserves f) → Exact (captured p) F →
          N+b ≤ C*F.card := by
  have hd : 0 < D := by omega
  refine ⟨2*(4*D)^D,by positivity,?_⟩
  intro N b hN hb
  by_cases hsmall : b ≤ N ∨ b < (2*D)^D
  · obtain ⟨hi,hr,_,hzero,hl⟩ := isolated_bound D N hD
    refine ⟨Fin N,inferInstance,pad D,Fintype.card_fin _,hi,hr,hzero.le.trans (Nat.zero_le _),?_⟩
    · intro F hf he
      have hlinear : N ≤ (4*D)^D*N := Nat.le_mul_of_pos_left _ (by positivity)
      have hbudget : b ≤ (4*D)^D*N := by
        rcases hsmall with h|h
        · exact h.trans hlinear
        · exact h.le.trans ((Nat.pow_le_pow_left (by omega : 2*D ≤ 4*D) D).trans
            (Nat.le_mul_of_pos_right _ hN))
      rw [mul_assoc,two_mul]
      have h := Nat.mul_le_mul_left ((4*D)^D) (hl F hf he)
      exact add_le_add (hlinear.trans h) (hbudget.trans h)
  · obtain ⟨hnb,hmin⟩ := not_or.mp hsmall
    obtain ⟨m,hm,hfit,hpow,hlarge⟩ := grid_size hd hN hb (Nat.not_lt.mp hmin)
    refine ⟨Label D m ⊕ Fin (N-2*D*m),inferInstance,padded,?_,padded_injective hd hm,
      padded_rational,(padded_count hD hm).trans hpow,?_⟩
    · rw [Fintype.card_sum,label_card,Fintype.card_fin,Nat.add_sub_of_le hfit]
    · intro F hf he
      have h := hlarge.le.trans (Nat.mul_le_mul_left _ (padded_bound hd hm F hf he))
      rw [mul_assoc,two_mul]
      exact add_le_add ((Nat.not_le.mp hnb).le.trans h) h

/-- The same budget gives a lower bound for the cost of a weight script. -/
theorem budget_script_lower (D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℕ, 0 < C ∧ ∀ N b : ℕ, 0 < N → b ≤ N.choose D →
      ∃ (I : Type) (_ : Fintype I) (p : I → Point D),
        Fintype.card I = N ∧ Function.Injective p ∧ (∀ i j, ∃ t : ℚ, p i j = (t:ℝ)) ∧
        count p ≤ b ∧ ∀ P : Code (Point D) I, solves p P → N+b ≤ C*P.cost := by
  obtain ⟨C,hC,h⟩ := budget_lower D hD
  refine ⟨C,hC,?_⟩
  intro N b hN hb
  obtain ⟨I,inst,p,hcard,hinj,hrat,hcount,hlower⟩ := h N b hN hb
  refine ⟨I,inst,p,hcard,hinj,hrat,hcount,?_⟩
  intro P hp
  obtain ⟨F,hF,hf,he⟩ := script_forms p P hp
  exact (hlower F hf he).trans (Nat.mul_le_mul_left C hF)

end
end Lumii.Localize
