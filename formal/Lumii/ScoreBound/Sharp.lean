import Lumii.ScoreBound.Binary
import Lumii.ScoreBound.Forms
import Lumii.ScoreBound.Distinct
import Lumii.ScoreBound.Tails
import Lumii.ScoreBound.Witness
import Lumii.Reduction.Schedule

/-!
Explicit rational inputs for the lower bound. The model restricts
the list of scores that enter the final maximum. The proof uses no bound
on their coefficients and allows arbitrary sharing before the maximum.
-/

open Lumii.Reduction Lumii.WeightScript

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

variable {D m : ℕ} (hD : 0 < D) (hm : 0 < m)

include hD hm

theorem extends_grid (x : Point D) :
    ∃ c : Choice D m, captured site x ⊆ pattern c := by
  apply extends_pattern hm
  intro j k l hk hl
  have hp := (abs_le.mp (axial hD hm x (j,k,true) ((mem_captured ..).mp hk))).1
  have hn := (abs_le.mp (axial hD hm x (j,l,false) ((mem_captured ..).mp hl))).2
  simp only [mark,↓reduceIte,Bool.false_eq_true] at hp hn
  by_contra! h
  have : (l.val : ℝ) + 1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt h
  linarith

theorem largest (x : Point D) :
    (captured (site (m:=m)) x).card ≤ D*(m+1) := by
  obtain ⟨c,h⟩ := extends_grid hD hm x
  exact (Finset.card_le_card h).trans (pattern_size c).le

theorem at_centre (h : Choice D m) : captured site (centre h) = pattern h := by
  ext i
  simp [pattern,witness hD hm]

/-- In dimension `D`, `2 D m` distinct rational sites have at least `m^D`
different maximum-cardinality ranges, each of size `D(m+1)`. -/
theorem grid :
    Fintype.card (Label D m) = 2*D*m ∧
    Function.Injective (site (D:=D) (m:=m)) ∧
    (∀ i : Label D m, ∀ j, ∃ q : ℚ, site i j = (q:ℝ)) ∧
    (∀ x : Point D, (captured (site (m:=m)) x).card ≤ D*(m+1)) ∧
    Fintype.card (Choice D m) = m^D ∧
    Function.Injective (fun h : Choice D m => captured (site (m:=m)) (centre h)) ∧
    ∀ h : Choice D m, (captured (site (m:=m)) (centre h)).card = D*(m+1) := by
  refine ⟨label_card D m,site_injective hD hm,site_rational,largest hD hm,
    choice_card D m,?_,?_⟩
  · simp only [at_centre hD hm]
    exact pattern_injective
  · intro h
    rw [at_centre hD hm,pattern_size]

theorem two_weight_bound (F : Finset (Score (Label D m)))
    (hf : ∀ f ∈ F, Preserves f) (h : Exact (captured site) F) : m^D ≤ F.card := by
  rw [← choice_card D m]
  exact count_forms (captured site) pattern (D*(m+1)) pattern_injective
    (fun a => ⟨centre a,at_centre hD hm a⟩) pattern_size (largest hD hm) F hf h

omit hD hm in
def solves {I : Type} [Fintype I] (p : I → Point D) (P : Code (Point D) I) : Prop :=
  ∀ w, binary w →
    let z := P.run w 0 (0,-1)
    z.2 = prize (captured p z.1) w ∧ ∀ x, prize (captured p x) w ≤ z.2

omit hD hm in
theorem script_forms {I : Type} [Fintype I] (p : I → Point D)
    (P : Code (Point D) I) (h : solves p P) :
    ∃ F : Finset (Score I), F.card ≤ P.cost ∧ (∀ f ∈ F, Preserves f) ∧ Exact (captured p) F := by
  obtain ⟨F,hF,hf,hmax⟩ := score_forms P
  refine ⟨F,hF,hf,?_⟩
  intro w hw
  let z := P.run w 0 (0,-1)
  obtain ⟨he,hopt⟩ := h w hw
  obtain ⟨_,hu,hl⟩ := hmax w (0,-1)
  refine ⟨z.1,fun y => (hopt y).trans he.le,fun f g => (hu f g).trans he.le,?_⟩
  rcases hl with hneg|⟨f,g,eq⟩
  · have hn : 0 ≤ prize (captured p z.1) w := Finset.sum_nonneg fun i _ => by
      rcases hw i with hi|hi <;> rw [hi] <;> norm_num
    have hfalse : 0 ≤ (-1 : ℝ) := hn.trans (he.symm.trans hneg).le
    norm_num at hfalse
  · exact ⟨f,g,eq.trans he⟩

/-- Even a program required to be correct only at weights 1 and 2 pays
the stated cost in the comparison and arithmetic model of `WeightScript`. -/
theorem script_lower (P : Code (Point D) (Label D m)) (h : solves site P) :
    m^D ≤ P.cost := by
  obtain ⟨F,hF,hf,he⟩ := script_forms site P h
  exact (two_weight_bound hD hm F hf he).trans hF

omit hD hm in
/-- The upper bound is for arbitrary nonnegative real weights. In
particular, the compiled program satisfies the binary-weight premise. -/
theorem script_upper {I : Type} [Fintype I] (p : I → Point (D+2)) :
    ∃ P : Code (Point (D+2)) I, solves p P ∧
      (P.cost : ℝ) ≤ (planFactor+8) * ((4+3*D : ℕ) : ℝ) * ((Fintype.card I : ℝ)+1)^(D+2) ∧
      ∀ w : I → ℝ, (∀ i, 0 ≤ w i) →
        let z := P.run w 0 (0,-1)
        z.2 = prize (captured p z.1) w ∧ ∀ x, prize (captured p x) w ≤ z.2 := by
  let L : List I := Finset.univ.toList
  have hall (i : I) : i ∈ L := by simp [L]
  let P := place L D p (fun _ => 1) (fun _ => true)
  obtain ⟨hc,he⟩ := placement_schedule L (by simp [L]) hall D p (fun _ => 1)
    (fun _ => true) (fun _ => zero_le_one)
  have correct (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
      let z := P.compile.run w 0 (0,-1)
      z.2 = prize (captured p z.1) w ∧ ∀ x, prize (captured p x) w ≤ z.2 := by
    unfold P
    rw [he w hw]
    have eq (x : Point (D+2)) :
        prize (captured p x) w = balls p (fun _ => 1) (fun _ => true) w x := by
      simp [prize,captured,Finset.sum_filter,balls,ballHit]
    simp only [eq]
    exact place_spec L hall D _ _ _ _ (fun _ => zero_le_one) hw
  refine ⟨P.compile,fun w hw => correct w (fun i => ?_),hc,correct⟩
  rcases hw i with hi|hi <;> rw [hi] <;> norm_num

end
end Lumii.ScoreBound
