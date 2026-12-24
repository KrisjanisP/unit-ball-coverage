import Lumii.Driver.Arithmetic
import Lumii.Reduction.Placement

/-! Vector operations on fixed-width records. -/

open Lumii.Reduction
open scoped InnerProductSpace

namespace Lumii.Driver.Circuit

variable {A X : Type} [Pack A] {a : X → A} {d : ℕ} {f g : X → Vec d} {b : X → ℝ}

theorem coord (hf : Circuit a f) (i : Fin d) : Circuit a (fun x => f x i) :=
  vec.mp hf i

theorem vadd (hf : Circuit a f) (hg : Circuit a g) : Circuit a (fun x => f x + g x) :=
  vec.mpr fun i => (hf.coord i).add (hg.coord i)

theorem vsub (hf : Circuit a f) (hg : Circuit a g) : Circuit a (fun x => f x - g x) :=
  vec.mpr fun i => (hf.coord i).sub (hg.coord i)

theorem vneg (hf : Circuit a f) : Circuit a (fun x => -f x) :=
  vec.mpr fun i => (hf.coord i).neg

theorem smul (hb : Circuit a b) (hf : Circuit a f) : Circuit a (fun x => b x • f x) :=
  vec.mpr fun i => hb.mul (hf.coord i)

theorem inner (hf : Circuit a f) (hg : Circuit a g) : Circuit a (fun x => ⟪f x,g x⟫_ℝ) := by
  apply (sum (fun x i => f x i * g x i) (fun i => (hf.coord i).mul (hg.coord i))).congr
  intro x
  simp only [PiLp.inner_apply, Real.inner_apply]

theorem norm (hf : Circuit a f) : Circuit a (fun x => ‖f x‖) := by
  apply (sum (fun x i => f x i ^ 2) (fun i => (hf.coord i).sq)).sqrt.congr
  intro x
  rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]

theorem dist (hf : Circuit a f) (hg : Circuit a g) : Circuit a (fun x => dist (f x) (g x)) :=
  (hf.vsub hg).norm.congr fun x => (dist_eq_norm (f x) (g x)).symm

theorem vzero (a : X → A) (d : ℕ) : Circuit a (fun _ => (0 : Vec d)) :=
  vec.mpr fun _ => zero a

theorem axis (a : X → A) (d : ℕ) : Circuit a (fun _ => @Lumii.Reduction.axis d) := by
  apply vec.mpr
  intro i
  by_cases h : i = 0
  · simpa [Lumii.Reduction.axis,h] using one a
  · simpa [Lumii.Reduction.axis,h] using zero a

theorem tip (hf : Circuit a f) : Circuit a (fun x => SphereDepth.tip (f x)) :=
  hf.norm.inv.smul hf

theorem nonzero (hf : Circuit a f) : Test a (fun x => f x ≠ 0) :=
  ((zero a).lt hf.norm).congr fun _ => norm_pos_iff

/-- The inverse is total, so a zero normal gives the identity reflection. -/
theorem reflect (hf : Circuit a f) (hg : Circuit a g) :
    Circuit a (fun x => (ℝ ∙ f x)ᗮ.reflection (g x)) := by
  have hk := hf.norm.sq.inv.mul (hf.inner hg)
  apply (hg.vsub ((hk.add hk).smul hf)).congr
  intro x
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    neg_sub, two_smul, add_smul, div_eq_inv_mul]
  rfl

theorem reflectSymm (hf : Circuit a f) (hg : Circuit a g) :
    Circuit a (fun x => (ℝ ∙ f x)ᗮ.reflection.symm (g x)) :=
  hf.reflect hg

end Lumii.Driver.Circuit
