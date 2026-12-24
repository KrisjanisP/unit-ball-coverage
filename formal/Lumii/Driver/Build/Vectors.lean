import Lumii.Driver.Build.Arithmetic
import Lumii.Driver.Vectors

/-! Explicit vector operations on fixed-width records. -/

open Lumii.Reduction
open scoped InnerProductSpace

namespace Lumii.Driver.Build.Net

variable {A X : Type} [Pack A] {a : X → A} {d : ℕ}

def vadd (u v : Net A (Vec d)) : Net A (Vec d) :=
  vec fun i => (u.coord i).add (v.coord i)

def vsub (u v : Net A (Vec d)) : Net A (Vec d) :=
  vec fun i => (u.coord i).sub (v.coord i)

def vneg (u : Net A (Vec d)) : Net A (Vec d) :=
  vec fun i => (u.coord i).neg

def smul (b : Net A ℝ) (u : Net A (Vec d)) : Net A (Vec d) :=
  vec fun i => b.mul (u.coord i)

def inner (u v : Net A (Vec d)) : Net A ℝ :=
  sum fun i : Fin d => (u.coord i).mul (v.coord i)

def norm (u : Net A (Vec d)) : Net A ℝ :=
  (sum fun i : Fin d => (u.coord i).sq).sqrt

def dist (u v : Net A (Vec d)) : Net A ℝ :=
  (u.vsub v).norm

def vzero (A : Type) [Pack A] (d : ℕ) : Net A (Vec d) :=
  vec fun _ => zero A

def axis (A : Type) [Pack A] (d : ℕ) : Net A (Vec (d + 1)) :=
  vec fun i => if i = 0 then one A else zero A

def tip (u : Net A (Vec d)) : Net A (Vec d) :=
  u.norm.inv.smul u

def nonzero (u : Net A (Vec d)) : Guard A :=
  (zero A).lt u.norm

/-- The inverse is total, so a zero normal gives the identity reflection. -/
def reflect (u v : Net A (Vec d)) : Net A (Vec d) :=
  let k := u.norm.sq.inv.mul (u.inner v)
  v.vsub ((k.add k).smul u)

def reflectSymm (u v : Net A (Vec d)) : Net A (Vec d) :=
  u.reflect v

namespace Rep

variable {u v : Net A (Vec d)} {f g : X → Vec d} {b : Net A ℝ} {s : X → ℝ}

theorem vadd (hf : u.Rep a f) (hg : v.Rep a g) :
    (u.vadd v).Rep a (fun x => f x + g x) :=
  vec fun i => (hf.coord i).add (hg.coord i)

theorem vsub (hf : u.Rep a f) (hg : v.Rep a g) :
    (u.vsub v).Rep a (fun x => f x - g x) :=
  vec fun i => (hf.coord i).sub (hg.coord i)

theorem vneg (hf : u.Rep a f) : u.vneg.Rep a (fun x => -f x) :=
  vec fun i => (hf.coord i).neg

theorem smul (hb : b.Rep a s) (hf : u.Rep a f) :
    (b.smul u).Rep a (fun x => s x • f x) :=
  vec fun i => hb.mul (hf.coord i)

theorem inner (hf : u.Rep a f) (hg : v.Rep a g) :
    (u.inner v).Rep a (fun x => ⟪f x,g x⟫_ℝ) := by
  apply (sum (f := fun x i => f x i * g x i) (fun i => (hf.coord i).mul (hg.coord i))).congr
  intro x
  simp only [PiLp.inner_apply, Real.inner_apply]

theorem norm (hf : u.Rep a f) : u.norm.Rep a (fun x => ‖f x‖) := by
  apply (sum (f := fun x i => f x i ^ 2) (fun i => (hf.coord i).sq)).sqrt.congr
  intro x
  rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]

theorem dist (hf : u.Rep a f) (hg : v.Rep a g) :
    (u.dist v).Rep a (fun x => Dist.dist (f x) (g x)) :=
  (hf.vsub hg).norm.congr fun x => (dist_eq_norm (f x) (g x)).symm

theorem vzero (a : X → A) (d : ℕ) : (Net.vzero A d).Rep a (fun _ => (0 : Vec d)) :=
  vec fun _ => zero a

theorem axis (a : X → A) (d : ℕ) :
    (Net.axis A d).Rep a (fun _ => @Lumii.Reduction.axis d) := by
  apply vec
  intro i
  by_cases h : i = 0
  · simpa [h, Lumii.Reduction.axis] using one a
  · simpa [h, Lumii.Reduction.axis] using zero a

theorem tip (hf : u.Rep a f) : u.tip.Rep a (fun x => SphereDepth.tip (f x)) :=
  hf.norm.inv.smul hf

theorem nonzero (hf : u.Rep a f) : u.nonzero.Rep a (fun x => f x ≠ 0) :=
  ((zero a).lt hf.norm).congr fun _ => norm_pos_iff

theorem reflect (hf : u.Rep a f) (hg : v.Rep a g) :
    (u.reflect v).Rep a (fun x => (ℝ ∙ f x)ᗮ.reflection (g x)) := by
  have hk := hf.norm.sq.inv.mul (hf.inner hg)
  apply (hg.vsub ((hk.add hk).smul hf)).congr
  intro x
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    neg_sub, two_smul, add_smul, div_eq_inv_mul]
  rfl

theorem reflectSymm (hf : u.Rep a f) (hg : v.Rep a g) :
    (u.reflectSymm v).Rep a (fun x => (ℝ ∙ f x)ᗮ.reflection.symm (g x)) :=
  hf.reflect hg

end Rep
end Lumii.Driver.Build.Net
