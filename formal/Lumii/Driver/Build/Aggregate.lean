import Lumii.Driver.Build.Passes
import Lumii.Driver.Aggregate

/-! Compile a universal test over an enumerated tape. -/

namespace Lumii.Driver.Build

variable {X A B : Type} [Pack A] [Pack B] {I : X → Type} [∀ x, Fintype (I x)]
  {a : X → A} {b : (x : X) → I x → B}

def Guard.every (p : Guard (A × B)) : Cmd A Bool :=
  let s := (p.cond (Net.zero (A × B)) (Net.one (A × B))).total
  s.seq (((Net.refl ℝ).eq (Net.zero ℝ)).decide.compute)

theorem every {p : Guard (A × B)} (L : (x : X) → List (I x)) (hL : Enumerates L)
    (P : (x : X) → I x → Prop) [dP : ∀ x, DecidablePred (P x)]
    (hc : p.Rep (fun t : Σ x, I x => (a t.1,b t.1 t.2)) (fun t => P t.1 t.2)) :
    p.every.Rep 1 a (tape L b) (fun x => @decide (∀ i, P x i) (Classical.propDecidable _)) := by
  let f (x : X) (i : I x) : ℝ := @ite ℝ (P x i) (dP x i) 0 1
  let d : DecidablePred (fun t : Σ x, I x => P t.1 t.2) := fun t => dP t.1 t.2
  let s (x : X) : ℝ := ∑ i, f x i
  have hs : (p.cond (Net.zero (A × B)) (Net.one (A × B))).total.Rep 1 a (tape L b) s :=
    Build.total L hL f (hc.cond (Net.Rep.zero _) (Net.Rep.one _))
  classical
  have hd := ((Net.Rep.refl s).eq (Net.Rep.zero s)).decide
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

end Lumii.Driver.Build
