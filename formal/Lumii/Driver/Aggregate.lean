import Lumii.Driver.Passes

/-!
Aggregate a decidable test over an enumerated finite index type.
-/

namespace Lumii.Driver
noncomputable section

variable {X A B : Type} [Pack A] [Pack B] {I : X → Type} [∀ x, Fintype (I x)]
  {a : X → A} {b : (x : X) → I x → B}

theorem every (L : (x : X) → List (I x)) (hL : Enumerates L) (P : (x : X) → I x → Prop)
    [dP : ∀ x, DecidablePred (P x)]
    (hc : Test (fun t : Σ x, I x => (a t.1,b t.1 t.2)) (fun t => P t.1 t.2)) :
    Computes 1 a (tape L b) (fun x => @decide (∀ i, P x i) (Classical.propDecidable _)) := by
  let f (x : X) (i : I x) : ℝ := @ite ℝ (P x i) (dP x i) 0 1
  let d : DecidablePred (fun t : Σ x, I x => P t.1 t.2) := fun t => dP t.1 t.2
  let s (x : X) : ℝ := ∑ i, f x i
  have hs : Computes 1 a (tape L b) s :=
    total L hL f (hc.cond (Circuit.zero _) (Circuit.one _))
  classical
  have hd := ((Circuit.refl s).eq (Circuit.zero s)).decide
  refine (hs.seq (hd.compute (tape L b) 1)).congr fun x => ?_
  refine @Bool.decide_congr _ _ _ (Classical.propDecidable _) ?_
  have hnn : ∀ i ∈ (Finset.univ : Finset (I x)), 0 ≤ f x i := fun i _ => by
    by_cases hp : P x i <;> simp [f,hp]
  have hzero (i : I x) : f x i = 0 ↔ P x i := by
    by_cases hp : P x i <;> simp [f,hp]
  change (∑ i, f x i) = 0 ↔ ∀ i, P x i
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  exact ⟨fun h i => (hzero i).mp (h i (Finset.mem_univ i)),
    fun h i _ => (hzero i).mpr (h i)⟩

end
end Lumii.Driver
