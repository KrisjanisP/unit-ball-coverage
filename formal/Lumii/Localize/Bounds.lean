import Lumii.Localize.Cost
import Lumii.Localize.Leaves
import Lumii.Localize.Winners
import Lumii.Localize.Script
import Lumii.ScoreBound.Sharp

/-!
The sum of the powers of the leaf sizes is comparable to the size plus
the number of coverable sets. Sorting is charged only to machine time,
since the arithmetic schedule for a fixed geometry already has its order.
-/

open Lumii.Driver Lumii.ScoreBound
namespace Lumii.Localize

variable {I : Type} [Fintype I] {D d n : ℕ}

theorem mass_bounds (D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℕ, 0 < C ∧ ∀ {I : Type} [Fintype I] (p : I → Point D) (L : List I),
      L.Nodup → (∀ i, i ∈ L) →
      let H := mass D (family p L)
      Fintype.card I + count p ≤ 2*H ∧ H ≤ C*(Fintype.card I + count p) := by
  obtain ⟨C,hC,h⟩ := family_bound D hD
  refine ⟨C,hC,fun p L hn hall => ⟨mass_lower hD p L hall, ?_⟩⟩
  exact (List.sum_le_sum (l := family p L)
    (fun X _ => Nat.pow_le_pow_left (Nat.le_succ X.length) D)).trans (h p L hn)

theorem work_bound (D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n : ℕ} (p : Fin n → Point D),
      work p (List.finRange D) (List.finRange n) ≤ C*(sorting n + count p) := by
  obtain ⟨C,_,h⟩ := family_bound D hD
  refine ⟨C+1,Nat.succ_pos _,fun {n} p => ?_⟩
  have hl := sorting_linear n
  have hb := h p (List.finRange n) (List.nodup_finRange n)
  rw [Fintype.card_fin] at hb
  rw [work, List.length_finRange, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  exact Nat.add_le_add (hb.trans (Nat.mul_le_mul_left C (Nat.add_le_add_right
    (by omega : n ≤ sorting n) _))) (Nat.le_add_right _ _)

theorem optimum (d : ℕ) (p : I → Point (d+2)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (L : List I) (hn : L.Nodup) (hall : ∀ i, i ∈ L) :
    let z := result d p w L
    z.2 = prize (captured p z.1) w ∧ ∀ y, prize (captured p y) w ≤ z.2 :=
  result_spec d p w hw L (fun _ h => family_nodup p L hn h)
    (fun x hx => family_cover p L (captured p x) hx (fun i _ => hall i) x
      (fun i hi => (mem_captured p x i).mp hi))

theorem result_weight (d : ℕ) (p : Fin n → Point (d+2)) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    let z := result d p w (List.finRange n)
    z.2 = weight p w z.1 ∧ ∀ y, weight p w y ≤ z.2 := by
  simpa only [prize,captured,Finset.sum_filter,weight] using
    optimum d p w hw (List.finRange n) (List.nodup_finRange n) List.mem_finRange

theorem schedule_bound (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ {I : Type} [Fintype I] (p : I → Point (d+2)) (L : List I),
      L.Nodup → (script d p L).cost ≤ C * (1 + Fintype.card I + count p) := by
  obtain ⟨A,hA,h⟩ := family_bound (d+2) (by omega)
  obtain ⟨B,hB,h'⟩ := script_cost d
  refine ⟨B*A,Nat.mul_pos hB hA,fun p L hn => (h' p L).trans ?_⟩
  rw [Nat.mul_assoc, Nat.add_assoc 1, Nat.mul_add A, Nat.mul_one]
  exact Nat.mul_le_mul_left B (Nat.add_le_add hA (h p L hn))

/-- Each witness is real-linear. Its maximum is exact for every nonnegative
assignment, in particular on the two-weight domain of `budget_lower`. -/
theorem budget_upper (D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℕ, 0 < C ∧ ∀ {I : Type} [Fintype I] (p : I → Point D) (b : ℕ), count p ≤ b →
      ∃ F : Finset (Score I), F.card ≤ C*(1 + Fintype.card I + b) ∧
        (∀ f ∈ F, ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧ Exact (captured p) F ∧
        ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → ∃ x,
          (∀ y, prize (captured p y) w ≤ prize (captured p x) w) ∧
          (∀ f ∈ F, f w ≤ prize (captured p x) w) ∧ ∃ f ∈ F, f w = prize (captured p x) w := by
  obtain ⟨d,rfl⟩ : ∃ d, D = d+2 := ⟨D-2, by omega⟩
  obtain ⟨C,hC,h⟩ := schedule_bound d
  refine ⟨C,hC,?_⟩
  intro I _ p b hb
  let L : List I := Finset.univ.toList
  have hn : L.Nodup := Finset.nodup_toList _
  have hall (i : I) : i ∈ L := by simp [L]
  obtain ⟨F,hF,hf,hx⟩ := linear_score_forms (script d p L)
  have exact_all (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) : ∃ x,
      (∀ y, prize (captured p y) w ≤ prize (captured p x) w) ∧
      (∀ f ∈ F, f w ≤ prize (captured p x) w) ∧ ∃ f ∈ F, f w = prize (captured p x) w := by
    let z := result d p w L
    obtain ⟨he,hopt⟩ := optimum d p w hw L hn hall
    have hr := hx w (0,-1)
    rw [script_run d p w hw] at hr
    refine ⟨z.1,fun y => (hopt y).trans he.le,fun f g => (hr.2.1 f g).trans he.le,?_⟩
    rcases hr.2.2 with hneg|⟨f,g,eq⟩
    · have hpos : 0 ≤ prize (captured p z.1) w := Finset.sum_nonneg fun i _ => hw i
      exact (neg_one_lt_zero.not_ge (hpos.trans (he.symm.trans hneg).le)).elim
    · exact ⟨f,g,eq.trans he⟩
  refine ⟨F,hF.trans ((h p L hn).trans (Nat.mul_le_mul_left C
    (Nat.add_le_add_left hb _))),hf,fun w hw => exact_all w (fun i => ?_),exact_all⟩
  rcases hw i with hi|hi <;> rw [hi] <;> norm_num

end Lumii.Localize
