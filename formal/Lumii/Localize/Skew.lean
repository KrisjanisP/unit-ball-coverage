import Lumii.Localize.SkewPolynomial
import Lumii.Localize.SkewTriangular
import Lumii.Localize.NearCount

namespace Lumii.Localize.Nearest

theorem skew_pairs {ι : Type} [Finite ι] {α : Type} [LinearOrder α] [Fintype α]
    (b d : ℕ) (A B : α → Finset ι) (hA : ∀ i, (A i).card ≤ b)
    (hB : ∀ i, (B i).card ≤ d) (hd : ∀ i, Disjoint (A i) (B i))
    (hx : ∀ i j, i < j → ¬ Disjoint (A i) (B j)) :
    Fintype.card α ≤ (b + d).choose d := by
  obtain ⟨code, test, hdegree, hsep⟩ := polynomial_separation (ι := ι) b d
  refine triangular_bound b d (fun i => code (A i)) (fun i => test (B i))
    (fun i => hdegree (B i) (hB i)) (fun i => (hsep (A i) (B i) (hA i)).mpr (hd i)) ?_
  intro i j hij
  exact not_ne_iff.mp fun h => hx i j hij ((hsep (A i) (B j) (hA i)).mp h)

theorem shallow_card {E ι : Type} [NormedAddCommGroup E] [Fintype ι]
    [InnerProductSpace ℝ E] (p : ι → E) (r : ι → ℝ) (s : E) (b : ℕ) :
    (shallow p r s b).ncard ≤ 1 + (misses p r s).card *
      (b + (Module.finrank ℝ E - 1)).choose (Module.finrank ℝ E - 1) :=
  shallow_bound p r s b (fun {_} _ _ => skew_pairs)

end Lumii.Localize.Nearest
