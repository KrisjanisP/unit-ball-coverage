import Lumii.Driver.Pack

/-!
Scalar arithmetic and tests on packed records. A test need only meet the
threshold in `Expr.yes`; its value need not be a normalized Boolean.
-/

open Lumii.PlaneCut.Ram

namespace Lumii.Driver
noncomputable section

variable {A X B : Type} [Pack A] [Pack B] {a : X → A}

def Test (a : X → A) (p : X → Prop) : Prop :=
  ∃ e : Expr (width A), ∀ x, e.yes (fields (a x)) ↔ p x

namespace Test

variable {p q : X → Prop}

theorem congr (hp : Test a p) (h : ∀ x, p x ↔ q x) : Test a q := by
  obtain ⟨e,he⟩ := hp
  exact ⟨e,fun x => (he x).trans (h x)⟩

theorem pull {Y : Type} (hp : Test a p) (f : Y → X) :
    Test (fun x => a (f x)) (fun x => p (f x)) := by
  obtain ⟨e,he⟩ := hp
  exact ⟨e,fun x => he (f x)⟩

theorem not (hp : Test a p) : Test a (fun x => ¬ p x) := by
  obtain ⟨e,he⟩ := hp
  refine ⟨e.strict .one,fun x => Iff.trans ?_ (not_congr (he x))⟩
  rw [Expr.yes_strict,Expr.val,Expr.yes,not_le]

theorem and (hp : Test a p) (hq : Test a q) : Test a (fun x => p x ∧ q x) := by
  obtain ⟨e,he⟩ := hp
  obtain ⟨d,hd⟩ := hq
  refine ⟨e.both d,fun x => ?_⟩
  rw [Expr.yes_both,he,hd]

theorem or (hp : Test a p) (hq : Test a q) : Test a (fun x => p x ∨ q x) := by
  obtain ⟨e,he⟩ := hp
  obtain ⟨d,hd⟩ := hq
  refine ⟨e.either d,fun x => ?_⟩
  rw [Expr.yes_either,he,hd]

theorem cond [DecidablePred p] {f g : X → B} (hp : Test a p)
    (hf : Circuit a f) (hg : Circuit a g) :
    Circuit a (fun x => if p x then f x else g x) := by
  obtain ⟨e,he⟩ := hp
  intro j
  obtain ⟨u,hu⟩ := hf j
  obtain ⟨v,hv⟩ := hg j
  refine ⟨.le .one e u v,fun x => ?_⟩
  have h : 1 ≤ e.val (fields (a x)) ↔ p x := he x
  simp only [Expr.val,h,hu,hv]
  split <;> rfl

end Test

namespace Circuit

variable {f g : X → ℝ}

theorem zero (a : X → A) : Circuit a (fun _ => (0 : ℝ)) :=
  scalar.mpr ⟨.zero,fun _ => rfl⟩

theorem one (a : X → A) : Circuit a (fun _ => (1 : ℝ)) :=
  scalar.mpr ⟨.one,fun _ => rfl⟩

theorem add (hf : Circuit a f) (hg : Circuit a g) : Circuit a (fun x => f x + g x) := by
  obtain ⟨u,hu⟩ := scalar.mp hf
  obtain ⟨v,hv⟩ := scalar.mp hg
  exact scalar.mpr ⟨u.add v,fun x => congrArg₂ (· + ·) (hu x) (hv x)⟩

theorem sub (hf : Circuit a f) (hg : Circuit a g) : Circuit a (fun x => f x - g x) := by
  obtain ⟨u,hu⟩ := scalar.mp hf
  obtain ⟨v,hv⟩ := scalar.mp hg
  exact scalar.mpr ⟨u.sub v,fun x => congrArg₂ (· - ·) (hu x) (hv x)⟩

theorem neg (hf : Circuit a f) : Circuit a (fun x => -f x) :=
  ((zero a).sub hf).congr fun x => zero_sub (f x)

theorem mul (hf : Circuit a f) (hg : Circuit a g) : Circuit a (fun x => f x * g x) := by
  obtain ⟨u,hu⟩ := scalar.mp hf
  obtain ⟨v,hv⟩ := scalar.mp hg
  exact scalar.mpr ⟨u.mul v,fun x => congrArg₂ (· * ·) (hu x) (hv x)⟩

theorem div (hf : Circuit a f) (hg : Circuit a g) : Circuit a (fun x => f x / g x) := by
  obtain ⟨u,hu⟩ := scalar.mp hf
  obtain ⟨v,hv⟩ := scalar.mp hg
  exact scalar.mpr ⟨u.div v,fun x => congrArg₂ (· / ·) (hu x) (hv x)⟩

theorem inv (hf : Circuit a f) : Circuit a (fun x => (f x)⁻¹) :=
  ((one a).div hf).congr fun x => one_div (f x)

theorem sq (hf : Circuit a f) : Circuit a (fun x => f x ^ 2) :=
  (hf.mul hf).congr fun x => (pow_two (f x)).symm

theorem sqrt (hf : Circuit a f) : Circuit a (fun x => Real.sqrt (f x)) := by
  obtain ⟨u,hu⟩ := scalar.mp hf
  exact scalar.mpr ⟨u.root,fun x => congrArg Real.sqrt (hu x)⟩

theorem sum {ι : Type} [Fintype ι] (f : X → ι → ℝ) (h : ∀ i, Circuit a (fun x => f x i)) :
    Circuit a (fun x => ∑ i, f x i) := by
  classical
  suffices ∀ s : Finset ι, Circuit a (fun x => ∑ i ∈ s, f x i) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero a
  | @insert i s hi ih => exact ((h i).add ih).congr fun x => (Finset.sum_insert hi).symm

theorem le (hf : Circuit a f) (hg : Circuit a g) : Test a (fun x => f x ≤ g x) := by
  obtain ⟨u,hu⟩ := scalar.mp hf
  obtain ⟨v,hv⟩ := scalar.mp hg
  refine ⟨u.weak v,fun x => ?_⟩
  rw [Expr.yes_weak,hu,hv]

theorem lt (hf : Circuit a f) (hg : Circuit a g) : Test a (fun x => f x < g x) := by
  obtain ⟨u,hu⟩ := scalar.mp hf
  obtain ⟨v,hv⟩ := scalar.mp hg
  refine ⟨u.strict v,fun x => ?_⟩
  rw [Expr.yes_strict,hu,hv]

theorem eq (hf : Circuit a f) (hg : Circuit a g) : Test a (fun x => f x = g x) :=
  ((hf.le hg).and (hg.le hf)).congr fun _ => le_antisymm_iff.symm

theorem max (hf : Circuit a f) (hg : Circuit a g) : Circuit a (fun x => max (f x) (g x)) :=
  ((hf.le hg).cond hg hf).congr fun x => (max_def (f x) (g x)).symm

theorem abs (hf : Circuit a f) : Circuit a (fun x => |f x|) :=
  (hf.max hf.neg).congr fun _ => abs_eq_max_neg.symm

theorem isTrue {f : X → Bool} (hf : Circuit a f) : Test a (fun x => f x = true) := by
  apply ((one a).le (flag.mp hf)).congr
  intro x
  cases f x <;> simp

theorem bool (a : X → A) (b : Bool) : Circuit a (fun _ => b) := by
  apply flag.mpr
  cases b
  · exact zero a
  · exact one a

end Circuit

theorem Test.decide {p : X → Prop} [DecidablePred p] (hp : Test a p) :
    Circuit a (fun x => decide (p x)) := by
  apply (hp.cond (Circuit.bool a true) (Circuit.bool a false)).congr
  intro x
  by_cases h : p x <;> simp [h]

end
end Lumii.Driver
