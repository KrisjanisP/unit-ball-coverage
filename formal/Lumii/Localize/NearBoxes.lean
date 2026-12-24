import Lumii.Localize.NearSupport
import Lumii.Driver.VoteStability

/-! Soundness of box certificates for all quotas in a squared-distance profile. -/

open Lumii.Driver.Consensus Lumii.SphereChart

namespace Lumii.Localize.Nearest

/-- A leaf either bounds the cost at its full possible depth by the box
distance, or uses a projection certificate for that depth alone. -/
inductive ProfileCert {n : ℕ} (v : Fin n → Space) (r : ℝ) (s : Space)
    (M : ℕ) (d : ℕ → ℝ) : AxisBox → Prop where
  | leaf {B : AxisBox} (bound : (possible v r B).card ≤ M)
      (cost : let u := (possible v r B).card
        d u ≤ B.distSq s ∨
          (0 < u ∧ d (u - 1) ≤ B.distSq s ∧
            ∃ (J : Finset (Fin n)) (x : Space), J ⊆ possible v r B ∧
              Closest s x (lens v (fun _ => r) J) ∧ d u = dist s x ^ 2)) :
      ProfileCert v r s M d B
  | split {B L R : AxisBox} (cover : ∀ y : Space, y ∈ B → y ∈ L ∨ y ∈ R)
      (left : ProfileCert v r s M d L) (right : ProfileCert v r s M d R) :
      ProfileCert v r s M d B

variable {n : ℕ} {v : Fin n → Space} {r : ℝ} {s : Space} {M : ℕ} {d : ℕ → ℝ}
  {B : AxisBox}

theorem ProfileCert.bound (cert : ProfileCert v r s M d B)
    (hm : MonotoneOn d (Set.Iic M)) {y : Space} (hy : y ∈ B) :
    (hits v r y).card ≤ M ∧ d (hits v r y).card ≤ dist s y ^ 2 := by
  induction cert with
  | @leaf B hu hcost =>
    let u := (possible v r B).card
    have hsub : hits v r y ⊆ possible v r B := hits_subset_possible hy
    have hh : (hits v r y).card ≤ u := Finset.card_le_card hsub
    have hM : (hits v r y).card ≤ M := hh.trans hu
    have hgap : B.distSq s ≤ dist s y ^ 2 := by
      simpa only [dist_comm y s] using AxisBox.distSq_le hy s
    have fromGap {k : ℕ} (hk : k ≤ M) (h : (hits v r y).card ≤ k)
        (hd : d k ≤ B.distSq s) : d (hits v r y).card ≤ dist s y ^ 2 :=
      (hm (Set.mem_Iic.mpr hM) (Set.mem_Iic.mpr hk) h).trans (hd.trans hgap)
    refine ⟨hM, ?_⟩
    rcases hcost with hd | ⟨_, hd, J, x, hJ, hproj, hdx⟩
    · exact fromGap hu hh hd
    · by_cases heq : (hits v r y).card = u
      · -- Full depth forces every possible label to be hit.
        have hall : hits v r y = possible v r B :=
          Finset.eq_of_subset_of_card_le hsub heq.ge
        have hyl : y ∈ lens v (fun _ => r) J := by
          intro i hi
          have hhit : i ∈ hits v r y := by simpa only [hall] using hJ hi
          exact (Finset.mem_filter.mp hhit).2
        have hdist : dist s x ≤ dist s y := le_of_not_gt fun hlt =>
          hlt.ne (congrArg (dist s) (hproj.2 y hyl hlt.le))
        rw [heq, hdx]
        exact pow_le_pow_left₀ dist_nonneg hdist 2
      · exact fromGap ((Nat.sub_le u 1).trans hu)
          (Nat.le_sub_one_of_lt (lt_of_le_of_ne hh heq)) hd
  | split cover _ _ ihL ihR => exact (cover y hy).elim ihL ihR

/-- Clamping into a root containing the votes and seed preserves all hits and
does not increase the distance to the seed. -/
theorem ProfileCert.global_bound (cert : ProfileCert v r s M d B)
    (hm : MonotoneOn d (Set.Iic M)) (hv : ∀ i, v i ∈ B) (hs : s ∈ B) (y : Space) :
    (hits v r y).card ≤ M ∧ d (hits v r y).card ≤ dist s y ^ 2 := by
  have hcard := Finset.card_le_card (hits_subset_clamp hv y (r := r))
  obtain ⟨hc, hd⟩ := cert.bound hm (B.clamp_mem y)
  have hy : (hits v r y).card ≤ M := hcard.trans hc
  have hdist : dist s (B.clamp y) ≤ dist s y := by
    simpa only [dist_comm s] using AxisBox.dist_clamp_le hs y
  exact ⟨hy, (hm (Set.mem_Iic.mpr hy) (Set.mem_Iic.mpr hc) hcard).trans
    (hd.trans (pow_le_pow_left₀ dist_nonneg hdist 2))⟩

/-- A feasible witness attaining a profile entry minimizes squared distance
among all points meeting its quota. No point can exceed the certified depth. -/
theorem ProfileCert.exact (cert : ProfileCert v r s M d B)
    (hm : MonotoneOn d (Set.Iic M)) (hv : ∀ i, v i ∈ B) (hs : s ∈ B)
    {q : ℕ} (hq : q ≤ M) {x : Space} (hx : q ≤ (hits v r x).card)
    (hdx : d q = dist s x ^ 2) :
    q ≤ (hits v r x).card ∧
      (∀ y : Space, q ≤ (hits v r y).card → dist s x ^ 2 ≤ dist s y ^ 2) ∧
      ∀ y : Space, (hits v r y).card ≤ M := by
  refine ⟨hx, ?_, fun y => (cert.global_bound hm hv hs y).1⟩
  intro y hy
  obtain ⟨hM, hd⟩ := cert.global_bound hm hv hs y
  rw [← hdx]
  exact (hm (Set.mem_Iic.mpr hq) (Set.mem_Iic.mpr hM) hy).trans hd

end Lumii.Localize.Nearest
