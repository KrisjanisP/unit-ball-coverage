import Lumii.Driver.VoteRefit
import Lumii.Driver.VoteCliques

/-! Lower bounds on the number of labels needed for a maximum-clique refit
to lose total depth. All optimizers are allowed; no positive radius or
nonempty input is required. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus
noncomputable section
open scoped Classical

variable {n : ℕ}

def MaxClique (v : Fin n → Space) (r : ℝ) (C : Finset (Fin n)) : Prop :=
  Clique (overlap v r) C ∧ ∀ D, Clique (overlap v r) D → D.card ≤ C.card

def IsRefit (v : Fin n → Space) (r : ℝ) (C : Finset (Fin n)) (x : Space) : Prop :=
  ∀ y, refitScore C (hits v r y) ≤ refitScore C (hits v r x)

def Deepest (v : Fin n → Space) (r : ℝ) (x : Space) : Prop :=
  ∀ y, (hits v r y).card ≤ (hits v r x).card

def Loses (v : Fin n → Space) (r : ℝ) (C : Finset (Fin n)) : Prop :=
  ∀ x, IsRefit v r C x → ¬Deepest v r x

theorem maxClique_exists (v : Fin n → Space) (r : ℝ) : ∃ C, MaxClique v r C := by
  let S := Finset.univ.filter (Clique (overlap v r))
  have mem (D : Finset (Fin n)) : D ∈ S ↔ Clique (overlap v r) D := by
    simp [S]
  have hempty : (∅ : Finset (Fin n)) ∈ S := (mem _).mpr (by simp [Clique])
  obtain ⟨C, hC, hmax⟩ := S.exists_max_image Finset.card ⟨∅, hempty⟩
  exact ⟨C, (mem C).mp hC, fun D hD => hmax D ((mem D).mpr hD)⟩

private theorem exists_hits_max (v : Fin n → Space) (r : ℝ) (f : Finset (Fin n) → ℕ) :
    ∃ x : Space, ∀ y, f (hits v r y) ≤ f (hits v r x) := by
  let R := Set.range (hits v r)
  let hR : R.Finite := Set.toFinite R
  let S := hR.toFinset
  have mem (x : Space) : hits v r x ∈ S := hR.mem_toFinset.mpr ⟨x, rfl⟩
  obtain ⟨T, hT, hmax⟩ := S.exists_max_image f ⟨_, mem 0⟩
  obtain ⟨x, hx⟩ := hR.mem_toFinset.mp hT
  refine ⟨x, fun y => ?_⟩
  rw [hx]
  exact hmax _ (mem y)

theorem refit_exists (v : Fin n → Space) (r : ℝ) (C : Finset (Fin n)) :
    ∃ x, IsRefit v r C x :=
  exists_hits_max v r (refitScore C)

theorem deepest_exists (v : Fin n → Space) (r : ℝ) : ∃ x, Deepest v r x :=
  exists_hits_max v r Finset.card

variable {v : Fin n → Space} {r : ℝ} {C : Finset (Fin n)} {x y : Space}

/-- Refit optimizers tie in total depth, so one suboptimal refit forces all to lose. -/
theorem loses_iff : Loses v r C ↔ ∃ x, IsRefit v r C x ∧ ¬Deepest v r x := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := refit_exists v r C
    exact ⟨x, hx, h x hx⟩
  · rintro ⟨x, hx, hl⟩ y hy hd
    have heq := (refitScore_eq_iff.mp (le_antisymm (hy x) (hx y))).2
    apply hl
    intro z
    rw [heq]
    exact hd z

theorem two_hits (hc : Clique (overlap v r) C) (h : 2 ≤ C.card) :
    ∃ t, 2 ≤ (hits v r t ∩ C).card := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h
  have hd := (hc i hi j hj hij).2
  refine ⟨midpoint ℝ (v i) (v j), Finset.one_lt_card.mpr ⟨i, ?_, j, ?_, hij⟩⟩
  · refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
    rw [dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hd]
  · refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj⟩
    rw [dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hd]

theorem IsRefit.pair (h : IsRefit v r C x) (hc : Clique (overlap v r) C)
    (hC : 2 ≤ C.card) : 2 ≤ (hits v r x ∩ C).card := by
  obtain ⟨t, ht⟩ := two_hits hc hC
  rcases refitScore_le_iff.mp (h t) with hlt | ⟨heq, _⟩
  · exact ht.trans hlt.le
  · exact ht.trans heq.le

private theorem refit_loss_inter (h : IsRefit v r C x)
    (hl : (hits v r x).card < (hits v r y).card) :
    (hits v r y ∩ C).card < (hits v r x ∩ C).card := by
  rcases refitScore_le_iff.mp (h y) with hlt | ⟨_, hle⟩
  · exact hlt
  · exact (hl.not_ge hle).elim

/-- Every depth improvement on a maximum-clique refit requires at least two
labels outside that clique. -/
theorem refit_loss (hc : MaxClique v r C) (h : IsRefit v r C x) (_hy : Deepest v r y)
    (hl : (hits v r x).card < (hits v r y).card) :
    3 ≤ (hits v r y).card ∧ (hits v r y).card ≤ C.card ∧ C.card + 2 ≤ n ∧ 5 ≤ n := by
  have hY := hc.2 _ (hits_clique v r y)
  have hxy := refit_loss_inter h hl
  have hx : (hits v r x ∩ C).card ≤ (hits v r x).card :=
    Finset.card_le_card Finset.inter_subset_left
  have hp := h.pair hc.1 (by omega)
  have hu : (hits v r y ∪ C).card ≤ n := by
    simpa using Finset.card_le_univ (hits v r y ∪ C)
  -- The improvement in depth and the loss of preferred labels each contribute one.
  have hcu := Finset.card_union_add_card_inter (hits v r y) C
  exact ⟨by omega, hY, by omega, by omega⟩

/-- If the deepest hit set is as large as a maximum clique, it is itself
a maximum clique whose refit can achieve that depth. -/
private theorem deepest_maxClique_refit (hc : MaxClique v r C) (hy : Deepest v r y)
    (heq : (hits v r y).card = C.card) :
    MaxClique v r (hits v r y) ∧ IsRefit v r (hits v r y) y := by
  refine ⟨⟨hits_clique v r y, fun D hD => (hc.2 D hD).trans heq.ge⟩, ?_⟩
  intro z
  apply refitScore_le_iff.mpr
  rw [Finset.inter_self]
  have hsub : (hits v r z ∩ hits v r y).card ≤ (hits v r y).card :=
    Finset.card_le_card Finset.inter_subset_right
  rcases lt_or_eq_of_le hsub with hlt | he
  · exact .inl hlt
  · exact .inr ⟨he, hy z⟩

theorem refit_loss_unique (hc : MaxClique v r C) (h : IsRefit v r C x) (hy : Deepest v r y)
    (hl : (hits v r x).card < (hits v r y).card)
    (hunique : ∀ D, MaxClique v r D → D = C) : 6 ≤ n := by
  obtain ⟨h₃, hYC, hn, _⟩ := refit_loss hc h hy hl
  have hs : (hits v r y).card < C.card := by
    refine lt_of_le_of_ne hYC ?_
    intro heq
    obtain ⟨hY, hyfit⟩ := deepest_maxClique_refit hc hy heq
    rw [hunique _ hY] at hyfit
    exact hl.ne (refitScore_eq_iff.mp (le_antisymm (hyfit x) (h y))).2
  omega

theorem refit_loss_all (hy : Deepest v r y)
    (hall : ∀ C, MaxClique v r C → ∀ x, IsRefit v r C x →
      (hits v r x).card < (hits v r y).card) : 6 ≤ n := by
  obtain ⟨C, hc⟩ := maxClique_exists v r
  obtain ⟨x, hx⟩ := refit_exists v r C
  obtain ⟨h₃, hYC, hn, _⟩ := refit_loss hc hx hy (hall C hc x hx)
  have hs : (hits v r y).card < C.card := by
    refine lt_of_le_of_ne hYC ?_
    intro heq
    obtain ⟨hY, hyfit⟩ := deepest_maxClique_refit hc hy heq
    exact (hall _ hY y hyfit).false
  omega

end
end Lumii.Driver.Consensus
