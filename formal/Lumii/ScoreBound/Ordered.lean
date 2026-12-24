import Lumii.ScoreBound.Forms

/-! Ordered offers of a weight script, including repeated scores and their points. -/

namespace Lumii.ScoreBound

open Lumii.PlaneCut Lumii.WeightScript

variable {X : Type}

open scoped Classical in
/-- The point and score at each `offer`, in execution order. -/
noncomputable def offers {I : Type} (Q : Code X I) (w : I → ℝ) (b : ℝ) : List (X × ℝ) :=
  match Q with
  | .nop => []
  | .offer x => [(x, b)]
  | .seq p q => offers p w b ++ offers q w b
  | .bump d p => offers p w (b + d.eval w)
  | .bank S f p => offers p (fun j => if j ∈ S then (f j).eval w else 0) b

variable {I : Type}

theorem run_eq_foldl_offers (Q : Code X I) (w : I → ℝ) (b : ℝ) (acc : X × ℝ) :
    Q.run w b acc = (offers Q w b).foldl best acc := by
  induction Q generalizing b acc <;> simp only [Code.run, offers, List.foldl_append,
    List.foldl_cons, List.foldl_nil, *]

private theorem ordered_offers_aux {J : Type} (Q : Code X J)
    (a : J → (I → ℝ) →ₗ[ℝ] ℝ) (b : (I → ℝ) →ₗ[ℝ] ℝ) :
    ∃ L : List (X × ((I → ℝ) →ₗ[ℝ] ℝ)), L.length ≤ Q.cost ∧
      ∀ w, offers Q (fun j => a j w) (b w) = L.map (fun p => (p.1, p.2 w)) := by
  classical
  revert a b
  induction Q <;> intro a b
  case nop => exact ⟨[], le_rfl, fun _ => rfl⟩
  case offer x => exact ⟨[(x, b)], le_rfl, fun _ => rfl⟩
  case seq p q ihp ihq =>
    obtain ⟨L, cL, hL⟩ := ihp a b
    obtain ⟨R, cR, hR⟩ := ihq a b
    refine ⟨L ++ R, ?_, fun w => ?_⟩
    · rw [List.length_append, Code.cost]
      exact Nat.add_le_add cL cR
    · rw [offers, hL w, hR w, List.map_append]
  case bump d p ih =>
    obtain ⟨g, hg⟩ := eval_linear d a
    obtain ⟨L, cL, hL⟩ := ih a (b + g)
    refine ⟨L, cL.trans (Nat.le_add_left _ _), fun w => ?_⟩
    rw [offers, hg w]
    exact hL w
  case bank J K S f p ih =>
    choose g hg using fun k => eval_linear (f k) a
    let a' : K → (I → ℝ) →ₗ[ℝ] ℝ := fun k => if k ∈ S then g k else 0
    obtain ⟨L, cL, hL⟩ := ih a' b
    refine ⟨L, cL.trans (Nat.le_add_left _ _), fun w => ?_⟩
    have he : (fun k => if k ∈ S then (f k).eval (fun j => a j w) else 0) =
        fun k => a' k w := by
      funext k
      by_cases hk : k ∈ S <;> simp [a', hk, hg]
    rw [offers, he]
    exact hL w

private theorem foldl_first (L : List (X × ((I → ℝ) →ₗ[ℝ] ℝ))) (w : I → ℝ)
    (acc : X × ℝ) :
    let z := (L.map (fun p => (p.1, p.2 w))).foldl best acc
    (z = acc ∧ ∀ p ∈ L, p.2 w ≤ acc.2) ∨
      (acc.2 < z.2 ∧ ∃ l r : List (X × ((I → ℝ) →ₗ[ℝ] ℝ)), ∃ x g,
        L = l ++ (x, g) :: r ∧ z = (x, g w) ∧
        (∀ p ∈ l, p.2 w < z.2) ∧ (∀ p ∈ r, p.2 w ≤ z.2)) := by
  induction L generalizing acc with
  | nil => exact Or.inl ⟨rfl, by simp⟩
  | cons p L ih =>
    obtain ⟨x, g⟩ := p
    simp only [List.map_cons, List.foldl_cons]
    rcases ih (best acc (x, g w)) with ⟨hz, hL⟩ | ⟨hlt, l, r, y, f, he, hz, hl, hr⟩
    · rw [hz]
      by_cases h : acc.2 < g w
      · have hb : best acc (x, g w) = (x, g w) := ite_eq_left h
        rw [hb] at hL ⊢
        exact Or.inr ⟨h, [], L, x, g, rfl, rfl, by simp, hL⟩
      · have hb : best acc (x, g w) = acc := ite_eq_right h
        rw [hb] at hL ⊢
        exact Or.inl ⟨rfl, by simp only [List.forall_mem_cons]; exact ⟨le_of_not_gt h, hL⟩⟩
    · refine Or.inr ⟨(left_le_best _ _).trans_lt hlt, (x, g) :: l, r, y, f,
        congrArg (List.cons (x, g)) he, hz, ?_, hr⟩
      rw [List.forall_mem_cons]
      exact ⟨(right_le_best _ _).trans_lt hlt, hl⟩

/-- One list works for all weights and incumbents. A strict improvement comes
from the first offer attaining the final score, with its original point. -/
theorem ordered_offers (Q : WeightScript.Code X I) :
    ∃ L : List (X × ((I → ℝ) →ₗ[ℝ] ℝ)), L.length ≤ Q.cost ∧
      (∀ w, offers Q w 0 = L.map (fun p => (p.1, p.2 w))) ∧
      ∀ (w : I → ℝ) (acc : X × ℝ),
        let z := Q.run w 0 acc
        z = (L.map (fun p => (p.1, p.2 w))).foldl best acc ∧
        (acc.2 < z.2 → ∃ l r : List (X × ((I → ℝ) →ₗ[ℝ] ℝ)), ∃ x g,
          L = l ++ (x, g) :: r ∧ z = (x, g w) ∧
          (∀ p ∈ l, p.2 w < z.2) ∧ (∀ p ∈ r, p.2 w ≤ z.2)) := by
  obtain ⟨L, cL, hL⟩ := ordered_offers_aux Q (fun i => LinearMap.proj (φ := fun _ : I => ℝ) i) 0
  refine ⟨L, cL, hL, fun w acc => ?_⟩
  have he : offers Q w 0 = L.map (fun p => (p.1, p.2 w)) := hL w
  rw [run_eq_foldl_offers, he]
  refine ⟨rfl, fun h => ?_⟩
  rcases foldl_first L w acc with ⟨hz, _⟩ | ⟨_, split⟩
  · rw [hz] at h
    exact (lt_irrefl _ h).elim
  · exact split

end Lumii.ScoreBound
