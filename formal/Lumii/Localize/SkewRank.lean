import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.MvPolynomial.Basic

namespace Lumii.Localize.Nearest

-- Pad each monomial to degree d with a dummy variable. The multiplicity of
-- `some i` still recovers the exponent of the original variable i.
private def padExponent (b d : ℕ) :
    {a : Fin b →₀ ℕ | a.sum (fun _ e => e) ≤ d} ↪ Sym (Option (Fin b)) d where
  toFun a := ⟨a.val.toMultiset.map some + Multiset.replicate (d - a.val.toMultiset.card) none, by
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate, Finsupp.card_toMultiset]
    exact Nat.add_sub_of_le a.property⟩
  inj' := by
    intro a a' h
    apply Subtype.ext
    ext i
    have hc := congrArg (fun s : Sym (Option (Fin b)) d =>
      (s : Multiset (Option (Fin b))).count (some i)) h
    simpa [Multiset.count_map_eq_count' some _ (Option.some_injective _),
      Multiset.count_replicate, Finsupp.count_toMultiset] using hc

theorem polynomial_rank (b d : ℕ) :
    Module.finrank ℚ (MvPolynomial.restrictTotalDegree (Fin b) ℚ d) ≤ (b + d).choose d := by
  unfold MvPolynomial.restrictTotalDegree
  rw [Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport ℚ _)]
  refine (Nat.card_le_card_of_injective (padExponent b d) (padExponent b d).injective).trans_eq ?_
  rw [Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin,
    Nat.succ_add, Nat.succ_sub_one]

end Lumii.Localize.Nearest
