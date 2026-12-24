import Lumii.Lens.Decision
import Lumii.Driver.Ball

/-! Fixed-dimensional circuits for the two rational sites of a lens. -/

namespace Lumii.Driver.Circuit

open Lumii.Lens

variable {A X : Type} [Pack A] {a : X → A}

theorem natConst (a : X → A) (n : ℕ) : Circuit a (fun _ => (n : ℝ)) := by
  induction n with
  | zero => exact (zero a).congr fun _ => Nat.cast_zero.symm
  | succ n ih => exact (ih.add (one a)).congr fun _ => (Nat.cast_succ n).symm

private theorem fixedPow {f : X → ℝ} (hf : Circuit a f) (n : ℕ) :
    Circuit a (fun x => f x ^ n) := by
  induction n with
  | zero => exact (one a).congr fun x => (pow_zero (f x)).symm
  | succ n ih => exact (ih.mul hf).congr fun x => (pow_succ (f x) n).symm

private theorem newtonCast {ξ : X → ℚ} (hξ : Circuit a (fun x => (ξ x : ℝ))) (n : ℕ) :
    Circuit a (fun x => (newton (ξ x) n : ℝ)) := by
  have h3 : Circuit a (fun _ => (3 : ℝ)) :=
    ((two a).add (one a)).congr fun _ => by norm_num
  induction n with
  | zero => exact (one a).congr fun _ => by simp [newton]
  | succ n ih =>
    exact ((ih.mul (h3.sub (((one a).add hξ).mul ih.sq))).div (two a)).congr fun x =>
      (newton_cast_succ (ξ x) n).symm

/-- Only the dimension and the side are fixed. Division is total, so compiling
the site coordinates does not require the geometric bounds on the input. -/
theorem lensSite {D : ℕ} (hd : 2 ≤ D) (s : Bool) :
    Circuit (fun x : ℕ × (Fin D → ℤ) => ((x.1 : ℝ), Lens.vec x.2))
      (fun x => (WithLp.toLp 2 (fun j => (site hd x.1 x.2 s j : ℝ)) : Reduction.Vec D)) := by
  let a := fun x : ℕ × (Fin D → ℤ) => ((x.1 : ℝ), Lens.vec x.2)
  let n := fun x : ℕ × (Fin D → ℤ) => normal (base D x.1) x.2
  change Circuit a _
  have hU : Circuit a (fun x => (x.1 : ℝ)) := (refl a).fst
  have hp (j : Fin D) : Circuit a (fun x => (x.2 j : ℝ)) := (refl a).snd.coord j
  have hBase : Circuit a (fun x => (base D x.1 : ℝ)) :=
    ((natConst a (32 * (D + 1) * D.factorial)).mul (hU.fixedPow D)).congr fun _ => by
      simp [base, minor, mul_assoc]
  have hB : Circuit a (fun x => (reachScale D x.1 : ℝ)) :=
    (hBase.fixedPow ((D + 1) ^ 2)).congr fun _ => by simp [reachScale]
  have hB4 := hB.fixedPow 4
  have hn (j : Fin D) : Circuit a (fun x => (n x j : ℝ)) :=
    ((hBase.fixedPow (j.val + 1)).sub (hp j)).congr fun _ => by simp [n, normal, shift]
  have hLast : Circuit a (fun x => (lastCoord hd (n x) : ℝ)) := hn ⟨D - 1, by omega⟩
  have hSq : Circuit a (fun x => (normSq (n x) : ℝ)) :=
    (sum (fun x j => (n x j : ℝ) ^ 2) fun j => (hn j).sq).congr fun _ => by simp [normSq]
  have hXi : Circuit a (fun x => (xi hd (n x) : ℝ)) :=
    ((hSq.div hLast.sq).sub (one a)).congr fun _ => by simp [xi]
  have hDisp : Circuit a (fun x => (displacement hd x.1 (n x) : ℝ)) :=
    ((hB4.mul (newtonCast hXi (steps D))).div hLast).congr fun _ => by simp [displacement]
  have hRad : Circuit a (fun x => (radius D x.1 : ℝ)) :=
    (hB4.add (hB.sq.div hB4)).congr fun _ => by simp [radius]
  apply Circuit.vec.mpr
  intro j
  cases s
  · exact (((hSq.inv.add hDisp.neg).div hRad).mul (hn j)).congr fun _ => by simp [site, n]
  · exact (((hSq.inv.add hDisp).div hRad).mul (hn j)).congr fun _ => by simp [site, n]

end Lumii.Driver.Circuit
