import Lumii.Driver.VoteStability

/-! Refit a fixed set of preferred labels, breaking ties by total depth.
The preferred set may be empty and need not be a clique. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus
noncomputable section
open scoped Classical

variable {n : ℕ} {C S T : Finset (Fin n)}

def refitScore (C S : Finset (Fin n)) : ℕ :=
  (n + 1) * (S ∩ C).card + S.card

private theorem refitScore_lt_of_inter_lt (h : (S ∩ C).card < (T ∩ C).card) :
    refitScore C S < refitScore C T := by
  have hs : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hm := Nat.mul_le_mul_left (n + 1) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at hm
  unfold refitScore
  omega

theorem refitScore_le_iff :
    refitScore C S ≤ refitScore C T ↔
      (S ∩ C).card < (T ∩ C).card ∨ (S ∩ C).card = (T ∩ C).card ∧ S.card ≤ T.card := by
  rcases lt_trichotomy (S ∩ C).card (T ∩ C).card with h | h | h
  · exact iff_of_true (refitScore_lt_of_inter_lt h).le (.inl h)
  · simp [refitScore, h]
  · exact iff_of_false (not_le_of_gt (refitScore_lt_of_inter_lt h)) (by omega)

theorem refitScore_eq_iff :
    refitScore C S = refitScore C T ↔
      (S ∩ C).card = (T ∩ C).card ∧ S.card = T.card := by
  rw [le_antisymm_iff, refitScore_le_iff, refitScore_le_iff]
  omega

theorem refitScore_mono (h : S ⊆ T) : refitScore C S ≤ refitScore C T :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.inter_subset_inter_right h)))
    (Finset.card_le_card h)

variable {v w : Fin n → Space} {r δ : ℝ} {k : ℕ} {B : AxisBox} {y : Space}

inductive RefitCert (v : Fin n → Space) (r : ℝ) (C : Finset (Fin n)) (k : ℕ) :
    AxisBox → Prop where
  | leaf {B : AxisBox} (bound : refitScore C (possible v r B) ≤ k) : RefitCert v r C k B
  | split {B L R : AxisBox} (cover : ∀ y : Space, y ∈ B → y ∈ L ∨ y ∈ R)
      (left : RefitCert v r C k L) (right : RefitCert v r C k R) : RefitCert v r C k B

theorem RefitCert.bound (cert : RefitCert v r C k B) (hy : y ∈ B) :
    refitScore C (hits v r y) ≤ k := by
  induction cert with
  | leaf h => exact (refitScore_mono (hits_subset_possible hy)).trans h
  | split cover _ _ ihL ihR => exact (cover y hy).elim ihL ihR

theorem RefitCert.global_bound_of_votes_mem (cert : RefitCert v r C k B)
    (hv : ∀ i, v i ∈ B) (y : Space) : refitScore C (hits v r y) ≤ k :=
  (refitScore_mono (hits_subset_clamp hv y)).trans (cert.bound (B.clamp_mem y))

private theorem hits_subset_of_move {a b : ℝ} (hmove : ∀ i, dist (v i) (w i) ≤ δ)
    (hr : a + δ ≤ b) (y : Space) : hits v a y ⊆ hits w b y := by
  intro i hi
  have hd : dist y (v i) ≤ a := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (dist_triangle y (v i) (w i)).trans ((add_le_add hd (hmove i)).trans hr)⟩

/-- The contracted witness remains optimal after every allowed vote motion. -/
theorem stable_refit (_hδ : 0 ≤ δ) (_hδr : δ ≤ r) (hv : ∀ i, v i ∈ B)
    (hwit : k ≤ refitScore C (hits v (r - δ) y)) (cert : RefitCert v (r + δ) C k B)
    (hmove : ∀ i, dist (v i) (w i) ≤ δ) :
    refitScore C (hits w r y) = k ∧ ∀ z : Space, refitScore C (hits w r z) ≤ k := by
  have lower := hits_subset_of_move hmove (sub_add_cancel r δ).le y
  have back : ∀ i, dist (w i) (v i) ≤ δ := fun i => (dist_comm _ _).trans_le (hmove i)
  have upper (z : Space) : refitScore C (hits w r z) ≤ k :=
    (refitScore_mono (hits_subset_of_move back le_rfl z)).trans (cert.global_bound_of_votes_mem hv z)
  exact ⟨le_antisymm (upper y) (hwit.trans (refitScore_mono lower)), upper⟩

/-- Label equality holds at this fixed witness, not necessarily at other optimizers. -/
theorem stable_refit_hits (hδ : 0 ≤ δ) (hδr : δ ≤ r) (hv : ∀ i, v i ∈ B)
    (hwit : k ≤ refitScore C (hits v (r - δ) y)) (cert : RefitCert v (r + δ) C k B)
    (hmove : ∀ i, dist (v i) (w i) ≤ δ) :
    hits w r y = hits v (r - δ) y := by
  have lower := hits_subset_of_move hmove (sub_add_cancel r δ).le y
  have heq := (stable_refit hδ hδr hv hwit cert hmove).1
  have scores := le_antisymm (heq.le.trans hwit) (refitScore_mono lower)
  exact (Finset.eq_of_subset_of_card_le lower (refitScore_eq_iff.mp scores).2.le).symm

end
end Lumii.Driver.Consensus
