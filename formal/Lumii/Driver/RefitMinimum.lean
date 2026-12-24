import Lumii.Driver.RefitExample

/-! Sharp input sizes for losing depth after a maximum-clique refit. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus

/-- Sizes admitting an input with at least one losing maximum clique. -/
def someRefitLossSizes : Set ℕ :=
  {n | ∃ (v : Fin n → Space) (r : ℝ), 0 ≤ r ∧ ∃ C, MaxClique v r C ∧ Loses v r C}

/-- Sizes admitting an input for which every maximum clique loses. -/
def allRefitLossSizes : Set ℕ :=
  {n | ∃ (v : Fin n → Space) (r : ℝ), 0 ≤ r ∧ ∀ C, MaxClique v r C → Loses v r C}

/-- Sizes admitting an input whose maximum clique is unique and loses. -/
def uniqueRefitLossSizes : Set ℕ :=
  {n | ∃ (v : Fin n → Space) (r : ℝ), 0 ≤ r ∧
    ∃ C, MaxClique v r C ∧ (∀ D, MaxClique v r D → D = C) ∧ Loses v r C}

private theorem depth_lt_of_not_deepest {n : ℕ} {v : Fin n → Space} {r : ℝ}
    {x y : Space} (hy : Deepest v r y) (hx : ¬Deepest v r x) :
    (hits v r x).card < (hits v r y).card := by
  refine lt_of_le_of_ne (hy x) ?_
  intro heq
  apply hx
  intro z
  rw [heq]
  exact hy z

/-- A losing maximum clique first occurs at five votes. For all maximum
cliques to lose, or for the unique maximum clique to lose, six are necessary. -/
theorem refit_minima :
    IsLeast someRefitLossSizes 5 ∧ IsLeast allRefitLossSizes 6 ∧
      IsLeast uniqueRefitLossSizes 6 := by
  open RefitExample in
  have hr : 0 ≤ radius := by norm_num [radius]
  open RefitExample in
  have hfive : 5 ∈ someRefitLossSizes := by
    obtain ⟨_, _, _, _, hmax, _, _, _, _, hfit, _⟩ := five_votes
    refine ⟨votes 5, radius, hr, C 5, (hmax _).mpr (.inl rfl), ?_⟩
    exact fun x hx hd => (hfit x hx).2.2.not_ge (hd hub)
  open RefitExample in
  have hsix : 6 ∈ allRefitLossSizes ∧ 6 ∈ uniqueRefitLossSizes := by
    obtain ⟨_, _, _, hmax, _, _, _, _, hfit⟩ := six_votes
    have hl (D) (hD : MaxClique (votes 6) radius D) : Loses (votes 6) radius D :=
      fun x hx hd => (hfit D hD x hx).2.2.not_ge (hd hub)
    have hC := (hmax (C 6)).mpr rfl
    exact ⟨⟨votes 6, radius, hr, hl⟩,
      ⟨votes 6, radius, hr, C 6, hC, fun D hD => (hmax D).mp hD, hl _ hC⟩⟩
  refine ⟨⟨hfive, ?_⟩, ⟨hsix.1, ?_⟩, ⟨hsix.2, ?_⟩⟩
  · rintro n ⟨v, r, _, C, hC, hl⟩
    obtain ⟨y, hy⟩ := deepest_exists v r
    obtain ⟨x, hx, hnx⟩ := loses_iff.mp hl
    exact (refit_loss hC hx hy (depth_lt_of_not_deepest hy hnx)).2.2.2
  · rintro n ⟨v, r, _, hl⟩
    obtain ⟨y, hy⟩ := deepest_exists v r
    exact refit_loss_all hy fun C hC x hx => depth_lt_of_not_deepest hy (hl C hC x hx)
  · rintro n ⟨v, r, _, C, hC, hu, hl⟩
    obtain ⟨y, hy⟩ := deepest_exists v r
    obtain ⟨x, hx, hnx⟩ := loses_iff.mp hl
    exact refit_loss_unique hC hx hy (depth_lt_of_not_deepest hy hnx) hu

end Lumii.Driver.Consensus
