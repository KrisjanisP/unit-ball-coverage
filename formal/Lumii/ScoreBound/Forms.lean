import Lumii.ScoreBound.Model
import Lumii.WeightScript

/-! Each score offered by a fixed arithmetic program at zero offset is linear. -/

namespace Lumii.ScoreBound

open Lumii.PlaneCut Lumii.WeightScript

theorem eval_linear {I J : Type} (e : Expr J) (a : J → (I → ℝ) →ₗ[ℝ] ℝ) :
    ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, ∀ w, e.eval (fun j => a j w) = g w := by
  induction e with
  | zero => exact ⟨0, fun _ => rfl⟩
  | var j => exact ⟨a j, fun _ => rfl⟩
  | add e d he hd =>
    obtain ⟨g, hg⟩ := he
    obtain ⟨h, hh⟩ := hd
    exact ⟨g + h, fun w => congrArg₂ (· + ·) (hg w) (hh w)⟩
  | sub e d he hd =>
    obtain ⟨g, hg⟩ := he
    obtain ⟨h, hh⟩ := hd
    exact ⟨g - h, fun w => congrArg₂ (· - ·) (hg w) (hh w)⟩

/-- Local banks change the wire type, but every offer remains a linear function
of the original weights, independent of the incumbent. -/
private theorem score_forms_aux {I J X : Type} (P : Code X J)
    (a : J → (I → ℝ) →ₗ[ℝ] ℝ) (b : (I → ℝ) →ₗ[ℝ] ℝ) :
    ∃ F : Finset (Score I), F.card ≤ P.cost ∧
      (∀ f ∈ F, ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
      ∀ (w : I → ℝ) (acc : X × ℝ),
        let v := (P.run (fun j => a j w) (b w) acc).2
        acc.2 ≤ v ∧ (∀ f ∈ F, f w ≤ v) ∧ (v = acc.2 ∨ ∃ f ∈ F, f w = v) := by
  classical
  revert a b
  induction P <;> intro a b
  case nop =>
    exact ⟨∅, by simp [Code.cost, Code.run]⟩
  case offer x =>
    refine ⟨{⇑b}, by simp [Code.cost], fun f hf => ⟨b, Finset.mem_singleton.mp hf⟩, ?_⟩
    intro w acc
    refine ⟨left_le_best acc (x, b w), ?_, ?_⟩
    · intro f hf
      rw [Finset.mem_singleton.mp hf]
      exact right_le_best acc (x, b w)
    · rcases best_cases acc (x, b w) with h | h
      · exact Or.inl (congrArg Prod.snd h)
      · exact Or.inr ⟨⇑b, Finset.mem_singleton_self _, (congrArg Prod.snd h).symm⟩
  case seq p q ihp ihq =>
    obtain ⟨F, cF, hF, runF⟩ := ihp a b
    obtain ⟨G, cG, hG, runG⟩ := ihq a b
    refine ⟨F ∪ G, (Finset.card_union_le F G).trans (Nat.add_le_add cF cG), ?_, ?_⟩
    · intro f hf
      exact (Finset.mem_union.mp hf).elim (hF f) (hG f)
    intro w acc
    obtain ⟨lF, uF, eF⟩ := runF w acc
    obtain ⟨lG, uG, eG⟩ := runG w (p.run (fun j => a j w) (b w) acc)
    refine ⟨lF.trans lG, ?_, ?_⟩
    · intro f hf
      exact (Finset.mem_union.mp hf).elim (fun h => (uF f h).trans lG) (uG f)
    · rcases eG with h | ⟨g, hg, h⟩
      · rcases eF with h' | ⟨f, hf, h'⟩
        · exact Or.inl (h.trans h')
        · exact Or.inr ⟨f, Finset.mem_union_left _ hf, h'.trans h.symm⟩
      · exact Or.inr ⟨g, Finset.mem_union_right _ hg, h⟩
  case bump d p ih =>
    obtain ⟨g, hg⟩ := eval_linear d a
    obtain ⟨F, cF, hF, runF⟩ := ih a (b + g)
    refine ⟨F, cF.trans (Nat.le_add_left _ _), hF, fun w acc => ?_⟩
    rw [Code.run, hg w]
    exact runF w acc
  case bank J K S f p ih =>
    choose g hg using fun k => eval_linear (f k) a
    let a' : K → (I → ℝ) →ₗ[ℝ] ℝ := fun k => if k ∈ S then g k else 0
    obtain ⟨F, cF, hF, runF⟩ := ih a' b
    refine ⟨F, cF.trans (Nat.le_add_left _ _), hF, fun w acc => ?_⟩
    have he : (fun k => if k ∈ S then (f k).eval (fun j => a j w) else 0) =
        fun k => a' k w := by
      funext k
      by_cases hk : k ∈ S <;> simp [a', hk, hg]
    rw [Code.run, he]
    exact runF w acc

theorem linear_score_forms {I X : Type} (P : WeightScript.Code X I) :
    ∃ F : Finset (Score I), F.card ≤ P.cost ∧
      (∀ f ∈ F, ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
      ∀ (w : I → ℝ) (acc : X × ℝ),
        let v := (P.run w 0 acc).2
        acc.2 ≤ v ∧ (∀ f ∈ F, f w ≤ v) ∧ (v = acc.2 ∨ ∃ f ∈ F, f w = v) := by
  exact score_forms_aux P (fun i => LinearMap.proj (φ := fun _ : I => ℝ) i) 0

theorem score_forms {I X : Type} (P : WeightScript.Code X I) :
    ∃ F : Finset (Score I), F.card ≤ P.cost ∧ (∀ f ∈ F, Preserves f) ∧
      ∀ (w : I → ℝ) (acc : X × ℝ),
        let v := (P.run w 0 acc).2
        acc.2 ≤ v ∧ (∀ f ∈ F, f w ≤ v) ∧ (v = acc.2 ∨ ∃ f ∈ F, f w = v) := by
  obtain ⟨F, cF, hF, runF⟩ := linear_score_forms P
  refine ⟨F, cF, ?_, runF⟩
  intro f hf
  obtain ⟨g, rfl⟩ := hF f hf
  simpa only [add_zero] using affine g 0

end Lumii.ScoreBound
