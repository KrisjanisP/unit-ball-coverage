import Lumii.ScoreBound.Tails

namespace Lumii.Localize.Tilt

open Lumii.ScoreBound
noncomputable section
open scoped Classical

abbrev Tag (d m e r : ℕ) := Label d m ⊕ Label 1 (e + 1) ⊕ Fin e ⊕ Fin r
abbrev Pick (d m e : ℕ) := Choice d m × Choice 1 (e + 1)

variable {d m e r : ℕ}

def profile (r : ℕ) (b : Pick d m e) : Finset (Tag d m e r) :=
  (pattern b.1).disjSum ((pattern b.2).disjSum
    ((Finset.univ : Finset (Fin e)).disjSum (Finset.univ : Finset (Fin r))))

def common (d m e r : ℕ) : Finset (Tag d m e r) :=
  (∅ : Finset (Label d m)).disjSum (({(0, Fin.last e, false)} : Finset (Label 1 (e + 1))).disjSum
    ((Finset.univ : Finset (Fin e)).disjSum (∅ : Finset (Fin r))))

def K (d m e r : ℕ) : ℕ := d * (m + 1) + 2 * (e + 1) + r

theorem profile_size (r : ℕ) (b : Pick d m e) : (profile r b).card = K d m e r := by
  simp only [profile, Finset.card_disjSum, pattern_size, Finset.card_univ,
    Fintype.card_fin, K]
  omega

theorem profile_injective (d m e r : ℕ) :
    Function.Injective (profile (d := d) (m := m) (e := e) r) := by
  intro b c h
  have h' := Finset.disjSum_inj.mp h
  exact Prod.ext (pattern_injective h'.1) (pattern_injective (Finset.disjSum_inj.mp h'.2).1)

theorem common_size (d m e r : ℕ) : (common d m e r).card = e + 1 := by
  simp only [common, Finset.card_disjSum, Finset.card_empty, Finset.card_singleton,
    Finset.card_univ, Fintype.card_fin, Nat.add_zero, Nat.zero_add]
  exact Nat.add_comm 1 e

theorem common_subset (r : ℕ) (b : Pick d m e) : common d m e r ⊆ profile r b := by
  unfold common profile
  refine Finset.disjSum_mono (Finset.empty_subset _) (Finset.disjSum_mono ?_ ?_)
  · rw [Finset.singleton_subset_iff]
    simpa [pattern, chosen] using Fin.le_last (b.2 0)
  · exact Finset.disjSum_mono (Finset.Subset.refl _) (Finset.empty_subset _)

theorem tag_card (d m e r : ℕ) : Fintype.card (Tag d m e r) = 2 * d * m + 3 * e + 2 + r := by
  simp only [Tag, Fintype.card_sum, label_card, Fintype.card_fin]
  omega

theorem pick_card (d m e : ℕ) : Fintype.card (Pick d m e) = m ^ d * (e + 1) := by
  simp only [Pick, Choice, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_one]

end
end Lumii.Localize.Tilt
