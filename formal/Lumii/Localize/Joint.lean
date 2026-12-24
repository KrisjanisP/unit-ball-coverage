import Lumii.Localize.Blocks
import Lumii.Localize.Bounds
import Lumii.Localize.Budget
import Lumii.Localize.JointSize
import Lumii.Localize.Neighbours

/-!
Sharp simultaneous dependence on a cap on unweighted depth and a budget
on the number of coverable sets of `D` labels. The lower bound needs just
weights 1 and 2, while one schedule works on the whole nonnegative orthant.
-/

open Lumii.ScoreBound Lumii.WeightScript
namespace Lumii.Localize

private theorem joint_count {I : Type} [Fintype I] {D K b : ℕ} (hD : 2 ≤ D)
    (p : I → Point D) (hk : ∀ x, (captured p x).card ≤ K) (hb : count p ≤ b) :
    let N := Fintype.card I
    let A := ((4*D+1)^D)^(D-1)
    1 + N + count p ≤ A * (1 + N + min b (N * K^(D-1))) := by
  intro N A
  have ha : 0 < A := by unfold A; positivity
  rw [Nat.mul_add A (1+N)]
  refine Nat.add_le_add (Nat.le_mul_of_pos_left _ ha) ?_
  rcases le_total b (N * K^(D-1)) with h|h
  · rw [min_eq_left h]
    exact hb.trans (Nat.le_mul_of_pos_left _ ha)
  · rw [min_eq_right h]
    have hcap := count_cap hD p hk
    rw [Nat.mul_pow, mul_left_comm] at hcap
    exact hcap

/-- The upper bound counts actual real-linear scores. It also bounds the
cost of the specific localized schedule, including repeated offers. -/
theorem joint_upper (D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℕ, 0 < C ∧ ∀ {I : Type} [Fintype I] (p : I → Point D) (K b : ℕ),
      (∀ x, (captured p x).card ≤ K) → count p ≤ b →
      let N := Fintype.card I
      let T := 1 + N + min b (N * K^(D-1))
      ∃ (P : Code (Point D) I) (F : Finset (Score I)),
        P.cost ≤ C*T ∧ F.card ≤ C*T ∧ solves p P ∧ Exact (captured p) F ∧
        (∀ f ∈ F, ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
        ∀ w : I → ℝ, (∀ i, 0 ≤ w i) →
          let z := P.run w 0 (0,-1)
          z.2 = prize (captured p z.1) w ∧ (∀ y, prize (captured p y) w ≤ z.2) ∧
          (∀ f ∈ F, f w ≤ z.2) ∧ ∃ f ∈ F, f w = z.2 := by
  obtain ⟨d,rfl⟩ : ∃ d, D = d+2 := ⟨D-2, by omega⟩
  let A := ((4*(d+2)+1)^(d+2))^(d+2-1)
  obtain ⟨B,hB,h⟩ := schedule_bound d
  refine ⟨B*A,by unfold A; positivity,?_⟩
  intro I _ p K b hk hb N T
  let L : List I := Finset.univ.toList
  let P := script d p L
  have hn : L.Nodup := Finset.nodup_toList _
  have hall (i : I) : i ∈ L := by simp [L]
  have hcost : P.cost ≤ B*A*T := by
    rw [Nat.mul_assoc]
    exact (h p L hn).trans (Nat.mul_le_mul_left B (joint_count hD p hk hb))
  obtain ⟨F,hF,hf,hmax⟩ := linear_score_forms P
  have run (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
      let z := P.run w 0 (0,-1)
      z.2 = prize (captured p z.1) w ∧ (∀ y, prize (captured p y) w ≤ z.2) ∧
      (∀ f ∈ F, f w ≤ z.2) ∧ ∃ f ∈ F, f w = z.2 := by
    have e : P.run w 0 (0,-1) = result d p w L := script_run _ _ _ hw _
    have ho := optimum d p w hw L hn hall
    have hm := hmax w (0,-1)
    rw [e] at hm ⊢
    refine ⟨ho.1,ho.2,hm.2.1,?_⟩
    rcases hm.2.2 with he|ha
    · have hpos : 0 ≤ prize (captured p (result d p w L).1) w :=
        Finset.sum_nonneg fun i _ => hw i
      exact (neg_one_lt_zero.not_ge (hpos.trans (ho.1.symm.trans he).le)).elim
    · exact ha
  have nn (w : I → ℝ) (hw : binary w) (i : I) : 0 ≤ w i := by
    rcases hw i with hi|hi <;> rw [hi] <;> norm_num
  refine ⟨P,F,hcost,hF.trans hcost,?_,?_,hf,run⟩
  · intro w hw
    have hw' := run w (nn w hw)
    exact ⟨hw'.1,hw'.2.1⟩
  · intro w hw
    have hw' := run w (nn w hw)
    refine ⟨(P.run w 0 (0,-1)).1,?_⟩
    rw [← hw'.1]
    exact hw'.2

/-- The same distinct rational instance forces the two lower bounds. -/
theorem joint_lower (D : ℕ) (hD : 2 ≤ D) :
    ∃ C : ℕ, 0 < C ∧ ∀ N K b : ℕ, 1 ≤ K → K ≤ N →
      let T := N + min b (N * K^(D-1))
      ∃ (I : Type) (_ : Fintype I) (p : I → Point D),
        Fintype.card I = N ∧ Function.Injective p ∧ (∀ i j, ∃ t : ℚ, p i j = (t:ℝ)) ∧
        (∀ x, (captured p x).card ≤ K) ∧ count p ≤ b ∧
        (∀ F : Finset (Score I), (∀ f ∈ F, Preserves f) → Exact (captured p) F →
          T ≤ C*F.card) ∧
        ∀ P : Code (Point D) I, solves p P → T ≤ C*P.cost := by
  let C := 2*(4*D)^D
  refine ⟨C,by unfold C; positivity,?_⟩
  intro N K b hk hN T
  have both {I : Type} [Fintype I] (p : I → Point D) (s : ℕ) (hs : T ≤ C*s)
      (hl : ∀ F : Finset (Score I), (∀ f ∈ F, Preserves f) → Exact (captured p) F →
        s ≤ F.card) :
      (∀ F : Finset (Score I), (∀ f ∈ F, Preserves f) → Exact (captured p) F →
        T ≤ C*F.card) ∧ ∀ P : Code (Point D) I, solves p P → T ≤ C*P.cost := by
    refine ⟨fun F hf he => hs.trans (Nat.mul_le_mul_left C (hl F hf he)),fun P hp => ?_⟩
    obtain ⟨F,hF,hf,he⟩ := script_forms p P hp
    exact hs.trans (Nat.mul_le_mul_left C ((hl F hf he).trans hF))
  rcases joint_size D N K b hD (hk.trans hN) hN with h|⟨m,t,r,hm,_,hn,hk',hb,hs⟩
  · obtain ⟨hi,hr,hmax,hzero,hl⟩ := isolated_bound D N hD
    exact ⟨Fin N,inferInstance,pad D,Fintype.card_fin _,hi,hr,fun x => (hmax x).trans hk,
      hzero.le.trans (Nat.zero_le _),both _ N h hl⟩
  · obtain ⟨I,inst,p,hc,hi,hr,hmax,hcount,hl⟩ := blocks D m t r hD hm
    exact ⟨I,inst,p,hc.trans hn,hi,hr,fun x => (hmax x).trans hk',hcount.trans hb,
      both p _ hs hl⟩

end Lumii.Localize
