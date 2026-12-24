import Lumii.ScoreBound.Approximation

/-! Two different demands cannot both agree with one pattern on all axes. -/

namespace Lumii.ScoreBound

theorem agreements_self {D m : ℕ} (b : Choice D m) : agreements b b = D := by
  simp [agreements]

theorem pair_agreements {D m : ℕ} {b b' : Choice D m} (hne : b ≠ b') (c : Choice D m) :
    agreements b c + agreements b' c < 2*D := by
  have hle (a : Choice D m) : agreements a c ≤ D := by
    calc
      agreements a c ≤ Fintype.card (Fin D) := by
        unfold agreements
        exact Finset.card_le_univ _
      _ = D := Fintype.card_fin D
  have hlt (a : Choice D m) (hac : a ≠ c) : agreements a c < D := by
    obtain ⟨j, hj⟩ : ∃ j : Fin D, a j ≠ c j := by
      by_contra h
      exact hac (funext fun j => by by_contra hj; exact h ⟨j, hj⟩)
    calc
      agreements a c < Fintype.card (Fin D) := by
        unfold agreements
        refine Finset.card_lt_univ_of_notMem (x := j) ?_
        intro hmem
        rw [Finset.mem_filter] at hmem
        exact hj hmem.2
      _ = D := Fintype.card_fin D
  by_cases hbc : b = c
  · have hb' : b' ≠ c := fun h => hne (hbc.trans h.symm)
    have h1 : agreements b c ≤ D := hle b
    have h2 : agreements b' c < D := hlt b' hb'
    omega
  · have h1 : agreements b c < D := hlt b hbc
    have h2 : agreements b' c ≤ D := hle b'
    omega

theorem agreement_count {s r : ℕ} (hr : 0 < r) : s ≤ r - 1 + s.choose r := by
  by_cases h : s < r
  · omega
  · have hle : r ≤ s := by omega
    clear h
    induction s, hle using Nat.le_induction with
    | base =>
      rw [Nat.choose_self]
      omega
    | succ n hn ih =>
      rw [Nat.choose_succ_left n r hr]
      have hpos : 0 < n.choose (r - 1) := Nat.choose_pos (by omega)
      omega

end Lumii.ScoreBound
