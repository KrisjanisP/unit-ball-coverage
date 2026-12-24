import Lumii.Lens.Decision
import Lumii.Driver.Rows

/-! Compute the height for the rational construction from integer point records. -/

open Lumii.SphereChart

namespace Lumii.Driver

private theorem rowHeight {X A : Type} [Pack A] {a : X → A} {D : ℕ}
    (p : X → Fin D → ℤ) (h : Circuit a (fun x => Lens.vec (p x))) (s : Finset (Fin D)) :
    Circuit a (fun x => (↑(s.sup fun j => (p x j).natAbs) : ℝ)) := by
  induction s using Finset.induction_on with
  | empty => simpa using Circuit.zero a
  | @insert j s _ ih =>
    apply ((h.coord j).abs.max ih).congr
    intro x
    rw [Finset.sup_insert]
    change _ = (↑(max (p x j).natAbs (s.sup fun i => (p x i).natAbs)) : ℝ)
    rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
    rfl

private theorem aboveNat {ι : Type} [Fintype ι] (f : ι → ℕ) :
    above (fun i => (f i : ℝ)) = 1 + ↑(Finset.univ.sup f) := by
  unfold above
  congr 1
  apply le_antisymm
  · refine Finset.max'_le _ _ _ ?_
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Nat.cast_nonneg _
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact Nat.cast_le.mpr (Finset.le_sup hi)
  · refine (Nat.le_floor_iff ?_).mp (Finset.sup_le ?_)
    · exact Finset.le_max' _ _ (by simp)
    · intro i _
      exact Nat.le_floor (Finset.le_max' _ _ (by simp))

theorem computeHeight {X : Type} {I : X → Type} [∀ x, Fintype (I x)] {D : ℕ}
    (L : (x : X) → List (I x)) (hL : Enumerates L) (p : (x : X) → I x → Fin D → ℤ) :
    Computes 1 (blank X) (tape L (fun x i => Lens.vec (p x i)))
      (fun x => (Lens.height (p x) : ℝ)) := by
  let f := fun x i => Finset.univ.sup fun j => (p x i j).natAbs
  let u := fun x => (blank X x, above (fun i => (f x i : ℝ)))
  refine (upper L hL (fun x i => (f x i : ℝ)) ?_).after ?_
  · have h := Circuit.refl (fun t : Σ x, I x => (blank X t.1, Lens.vec (p t.1 t.2)))
    exact rowHeight (fun t : Σ x, I x => p t.1 t.2) h.snd Finset.univ
  · apply ((Circuit.two u).max ((Circuit.refl u).snd.sub (Circuit.one u))).congr
    intro x
    simp only [u, aboveNat, add_sub_cancel_left, Lens.height, Nat.cast_max, Nat.cast_ofNat, f]

end Lumii.Driver
