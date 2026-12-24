import Lumii.OneCall.Separated

/-! Realize the joined score as one indexed family of weighted circles. -/

open Lumii.SphereChart Lumii.CapTransfer

namespace Lumii.OneCall
noncomputable section

variable {I J : Type}

def centers (c : I → Plane) (e : J → Plane) (v : Plane) : (I ⊕ Unit) ⊕ J → Plane
  | .inl (.inl i) => c i
  | .inl (.inr _) => 0
  | .inr j => e j + v

def fields (q : I → ℝ) (k : ℝ) (p : J → ℝ) : (I ⊕ Unit) ⊕ J → ℝ
  | .inl (.inl i) => q i
  | .inl (.inr _) => k
  | .inr j => p j

theorem combined [Fintype I] [Fintype J] (c : I → Plane) (q w u : I → ℝ)
    (e : J → Plane) (p l h : J → ℝ) (K d : ℝ) (v : Plane) (hd : 0 < d) (x : Plane) :
    circleScore (centers c e v) (fields q (d ^ 2) p) (fields w K l) (fields u 0 h) x =
      joined (circleScore c q w u) (circleScore e p l h) K d v x := by
  classical
  unfold circleScore joined
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  simp only [centers, fields, sub_zero, ite_self, add_zero, sq_le_sq₀ (norm_nonneg x) hd.le,
    sub_add_eq_sub_sub_swap]
  congr!

theorem fields_pos {q : I → ℝ} {p : J → ℝ} {k : ℝ}
    (hq : ∀ i, 0 < q i) (hk : 0 < k) (hp : ∀ j, 0 < p j) : ∀ t, 0 < fields q k p t
  | .inl (.inl i) => hq i
  | .inl (.inr _) => hk
  | .inr j => hp j

theorem fields_nonneg {q : I → ℝ} {p : J → ℝ} {k : ℝ}
    (hq : ∀ i, 0 ≤ q i) (hk : 0 ≤ k) (hp : ∀ j, 0 ≤ p j) : ∀ t, 0 ≤ fields q k p t
  | .inl (.inl i) => hq i
  | .inl (.inr _) => hk
  | .inr j => hp j

end
end Lumii.OneCall
