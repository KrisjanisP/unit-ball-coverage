import Lumii.Localize.NearBoxes
import Lumii.Localize.NearNormal

/-! Stability of quota distances and disjoint maximum-depth hits. -/

open Lumii.Driver.Consensus Lumii.SphereChart

namespace Lumii.Localize.Nearest

variable {n : ℕ} {v w : Fin n → Space} {r δ η : ℝ} {s t : Space}

private theorem perturb_hit_sandwich (hmove : ∀ i, dist (v i) (w i) ≤ δ) (x : Space) :
    hits v (r - δ) x ⊆ hits w r x ∧ hits w r x ⊆ hits v (r + δ) x := by
  constructor
  · intro i hi
    have h := (dist_triangle x (v i) (w i)).trans
      (add_le_add (Finset.mem_filter.mp hi).2 (hmove i))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [sub_add_cancel] using h⟩
  · intro i hi
    have hback : dist (w i) (v i) ≤ δ := by simpa only [dist_comm (w i) (v i)] using hmove i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (dist_triangle x (w i) (v i)).trans (add_le_add (Finset.mem_filter.mp hi).2 hback)⟩

/-- Every fixed query has nested hit sets. The perturbed nearest-quota distance
lies between the endpoint distances, up to the seed displacement. -/
theorem quota_sandwich (_hδ : 0 ≤ δ) (_hη : 0 ≤ η)
    (hmove : ∀ i, dist (v i) (w i) ≤ δ) (hseed : dist s t ≤ η)
    {k : ℕ} {xc xe xp : Space}
    (hc : k ≤ (hits v (r - δ) xc).card ∧
      ∀ x : Space, k ≤ (hits v (r - δ) x).card → dist s xc ≤ dist s x)
    (he : k ≤ (hits v (r + δ) xe).card ∧
      ∀ x : Space, k ≤ (hits v (r + δ) x).card → dist s xe ≤ dist s x)
    (hp : k ≤ (hits w r xp).card ∧
      ∀ x : Space, k ≤ (hits w r x).card → dist t xp ≤ dist t x) :
    (∀ x : Space, hits v (r - δ) x ⊆ hits w r x ∧ hits w r x ⊆ hits v (r + δ) x) ∧
      dist s xe - η ≤ dist t xp ∧ dist t xp ≤ dist s xc + η := by
  have hsub := perturb_hit_sandwich (r := r) hmove
  refine ⟨hsub, ?_, ?_⟩
  · have hmin := he.2 xp (hp.1.trans (Finset.card_le_card (hsub xp).2))
    linarith only [hmin, dist_triangle s t xp, hseed]
  · have hmin := hp.2 xc (hc.1.trans (Finset.card_le_card (hsub xc).1))
    have hback : dist t s ≤ η := by simpa only [dist_comm t s] using hseed
    linarith only [hmin, dist_triangle t s xc, hback]

/-- Endpoint depth and distance bounds preserve the optimum, a nearby
one-short witness, and disjointness of all optimum hit sets from the new seed. -/
theorem stable_jump (_hδ : 0 ≤ δ) (_hη : 0 ≤ η)
    (hmove : ∀ i, dist (v i) (w i) ≤ δ) (hseed : dist s t ≤ η)
    {M : ℕ} {A B : ℝ}
    (hattain : ∃ x : Space, M ≤ (hits v (r - δ) x).card)
    (hcap : ∀ x : Space, (hits v (r + δ) x).card ≤ M)
    (hnear : ∃ x : Space, M - 1 ≤ (hits v (r - δ) x).card ∧ dist s x ≤ A)
    (hfar : ∀ x : Space, M ≤ (hits v (r + δ) x).card → B ≤ dist s x)
    (hgap : 2 * r < B - η) :
    ((∃ x : Space, (hits w r x).card = M) ∧ ∀ x : Space, (hits w r x).card ≤ M) ∧
      (∃ x : Space, M - 1 ≤ (hits w r x).card ∧ dist t x ≤ A + η) ∧
      ∀ x : Space, M ≤ (hits w r x).card →
        B - η ≤ dist t x ∧ Disjoint (hits w r x) (hits w r t) := by
  have hsub := perturb_hit_sandwich (r := r) hmove
  have hupper (x : Space) := (Finset.card_le_card (hsub x).2).trans (hcap x)
  obtain ⟨xc, hxc⟩ := hattain
  obtain ⟨xn, hxn, hdist⟩ := hnear
  refine ⟨⟨⟨xc, le_antisymm (hupper xc) (hxc.trans (Finset.card_le_card (hsub xc).1))⟩,
    hupper⟩, ⟨xn, hxn.trans (Finset.card_le_card (hsub xn).1), ?_⟩, ?_⟩
  · have hback : dist t s ≤ η := by simpa only [dist_comm t s] using hseed
    linarith only [dist_triangle t s xn, hback, hdist]
  · intro x hx
    have hfar' := hfar x (hx.trans (Finset.card_le_card (hsub x).2))
    have hdist' : B - η ≤ dist t x := by
      linarith only [hfar', dist_triangle s t x, hseed]
    refine ⟨hdist', Finset.disjoint_left.mpr ?_⟩
    intro i hi ht
    exact (distant_disjoint w r t x (hgap.trans_le hdist') i
      (Finset.mem_filter.mp ht).2).not_ge (Finset.mem_filter.mp hi).2

end Lumii.Localize.Nearest
