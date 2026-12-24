import Lumii.Lens.Equations
import Lumii.Driver.Interface

/-! A scan of the point tape with a fixed-width header of equation columns. -/

open Lumii.Reduction Lumii.Lens.Elimination

namespace Lumii.Driver
noncomputable section
open scoped Classical

local instance {d : ℕ} : Pack (Columns d) where
  width := (d+1) * width (Equation d)
  fields M i :=
    let jk := finProdFinEquiv.symm i
    fields (M.get jk.1) jk.2

section
variable {X A : Type} [Pack A] {a : X → A} {d : ℕ} {M : X → Columns d}

private theorem Circuit.columns :
    Circuit a M ↔ ∀ j, Circuit a (fun x => (M x).get j) := by
  constructor
  · intro h j k
    obtain ⟨e,he⟩ := h (finProdFinEquiv (j,k))
    refine ⟨e,fun x => ?_⟩
    simp only [fields,Equiv.symm_apply_apply] at he
    exact he x
  · intro h i
    let jk := finProdFinEquiv.symm (show Fin ((d+1) * width (Equation d)) from i)
    exact h jk.1 jk.2

private theorem Circuit.initialColumns (a : X → A) (d : ℕ) :
    Circuit a (fun _ => initial d) := by
  apply Circuit.columns.mpr
  intro j
  cases j using Fin.cases with
  | zero => exact (Circuit.vzero a d).pair (Circuit.one a)
  | succ j =>
    have h : Circuit a (fun _ => EuclideanSpace.single j (1 : ℝ)) := by
      apply Circuit.vec.mpr
      intro k
      by_cases hk : k = j
      · simpa [hk] using Circuit.one a
      · simpa [hk] using Circuit.zero a
    exact h.pair (Circuit.zero a)

private theorem Circuit.pickEquation (hM : Circuit a M) (r : X → Equation d → ℝ)
    (hr : ∀ j, Circuit a (fun x => r x ((M x).get j))) :
    Circuit a (fun x => pick (M x) (r x)) := by
  unfold pick
  generalize List.finRange (d+1) = L
  induction L with
  | nil => exact (Circuit.vzero a d).pair (Circuit.zero a)
  | cons j L ih => exact ((hr j).eq (Circuit.zero a)).cond ih (Circuit.columns.mp hM j)

private theorem Circuit.eliminateColumns {p : X → Vec d} (hM : Circuit a M) (hp : Circuit a p) :
    Circuit a (fun x => eliminate (M x) (p x)) := by
  have col := Circuit.columns.mp hM
  have hr (j : Fin (d+1)) := ((col j).fst.inner hp).sub (col j).snd
  have v := hM.pickEquation (fun x => residual (p x)) hr
  apply Circuit.columns.mpr
  intro j
  have c := (hr j).div ((v.fst.inner hp).sub v.snd)
  exact ((col j).fst.vsub (c.smul v.fst)).pair ((col j).snd.sub (c.mul v.snd))

end

theorem equation_scan {X A : Type} [Pack A] {n : X → ℕ} {d : ℕ} (a : X → A)
    (p : (x : X) → Fin (n x) → Vec d) (keep : (x : X) → Fin (n x) → Bool)
    (hc : Circuit (fun t : Σ x, Fin (n x) => (a t.1,p t.1 t.2)) (fun t => keep t.1 t.2)) :
    Computes 1 a (tape (order n) p) (fun x => solve (p x) (keep x)) := by
  let step := fun x => update (p x) (keep x)
  have scan := accumulate (b := p) (order n) step (Circuit.initialColumns a d) (by
    let view := fun t : Σ x, Columns d × Fin (n x) => (a t.1,t.2.1,p t.1 t.2.2)
    have i := Circuit.refl view
    have flag := (i.fst.pair i.snd.snd).trans
      (hc.pull (fun t : Σ x, Columns d × Fin (n x) => ⟨t.1,t.2.2⟩))
    exact flag.isTrue.cond (i.snd.fst.eliminateColumns i.snd.snd) i.snd.fst)
  apply scan.after
  have i := Circuit.refl (fun x => (a x,(order n x).foldl (step x) (initial d)))
  exact i.snd.pickEquation (fun _ v => ‖v.1‖) (fun j => (Circuit.columns.mp i.snd j).fst.norm)

end
end Lumii.Driver
