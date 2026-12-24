import Lumii.Driver.LocalCaps

/-! Search the sphere of each displacement, retaining no table of
displacements between searches. The initial zero offer also handles
two empty clouds. -/

open Lumii.SphereChart Lumii.Reduction

namespace Lumii.Driver.Consensus
noncomputable section
open scoped Classical

variable {n : ℕ}

def slotOrder (n : ℕ) := (List.finRange n) ×ˢ (List.finRange 64)

theorem slot_order (n : ℕ) :
    (slotOrder n).Perm (Finset.univ : Finset (Fin n × Fin 64)).toList := by
  have hd : (slotOrder n).Nodup := (List.nodup_finRange n).product (List.nodup_finRange 64)
  rw [List.perm_ext_iff_of_nodup hd (Finset.nodup_toList _)]
  rintro ⟨i,j⟩
  simp [slotOrder, List.mem_product]

def direction (p q : Fin n → Space) (a : Space) :=
  let c := localRow p q a
  (capBase (slotOrder n) (fun e => (c e).1) (fun e => (c e).2.1)).run (fun e => (c e).2.2)

def trial (p q : Fin n → Space) (a : Space) :=
  retag (a + ·) (direction p q a)

theorem trial_spec (p : Fin n → Space) {q : Fin n → Space} (hq : Separated q)
    (a : Space) :
    let z := trial p q a
    z.2 = ((contacts p q z.1).card:ℝ) ∧
      ∀ y, dist y a = 1 → ((contacts p q y).card:ℝ) ≤ z.2 := by
  let c := localRow p q a
  have hs := capBase_spec (slotOrder n) (fun e => (slot_order n).mem_iff.mpr (by simp))
    (fun e => (c e).1) (fun e => (c e).2.1) (fun e => (c e).2.2)
    (fun e => slots_nonneg a (p e.1) q e.2)
  obtain ⟨hu,he,hm⟩ := hs
  refine ⟨he.trans (local_score p hq a hu), fun y hy => ?_⟩
  rw [dist_eq_norm] at hy
  have hc : a + (y - a) = y := by abel
  have hb := (local_score p hq a hy).symm.le.trans (hm _ hy)
  rw [hc] at hb
  exact hb

def bySource (p q : Fin n → Space) (i : Fin n) :=
  scan (0,0) (List.finRange n) (fun j => trial p q (q j - p i))

def matchResult (p q : Fin n → Space) :=
  scan (0,0) (List.finRange n) (bySource p q)

theorem match_result (p : Fin n → Space) {q : Fin n → Space} (hq : Separated q) :
    let z := matchResult p q
    z.2 = ((contacts p q z.1).card:ℝ) ∧ ∀ y, (contacts p q y).card ≤ (contacts p q z.1).card := by
  let z := matchResult p q
  obtain ⟨casesZ,initZ,allZ⟩ := scan_spec (0,0) (List.finRange n) (bySource p q)
  have each (i : Fin n) := scan_spec (0,0) (List.finRange n) (fun j => trial p q (q j - p i))
  have valid : z.2 ≤ ((contacts p q z.1).card:ℝ) := by
    rcases casesZ with hz | ⟨i,_,hz⟩
    · rw [show z = _ from hz]
      exact Nat.cast_nonneg _
    · rw [show z = bySource p q i from hz]
      rcases (each i).1 with hi | ⟨j,_,hi⟩
      · rw [show bySource p q i = _ from hi]
        exact Nat.cast_nonneg _
      · rw [show bySource p q i = trial p q (q j - p i) from hi]
        exact (trial_spec p hq _).1.le
  have bound (y : Space) : ((contacts p q y).card:ℝ) ≤ z.2 := by
    by_cases hn : n = 0
    · subst n
      have hzero : (contacts p q y).card = 0 := by simp [contacts]
      rw [hzero, Nat.cast_zero]
      exact initZ
    let : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain ⟨x,⟨i,j⟩,hx,hm⟩ := exists_tight_closedBall_max (shifts p q) zero_le_one
    have hcard : (contacts p q y).card ≤ (contacts p q x).card := hm y
    exact (Nat.cast_le.mpr hcard).trans (((trial_spec p hq (q j - p i)).2 x hx).trans
      (((each i).2.2 j (List.mem_finRange j)).trans (allZ i (List.mem_finRange i))))
  exact ⟨le_antisymm valid (bound z.1), fun y => Nat.cast_le.mp ((bound y).trans valid)⟩

theorem separated_matching {p q : Fin n → Space} (hp : Separated p) (hq : Separated q) :
    let z := matchResult p q
    let J := contacts p q z.1
    MatchingAt p q z.1 J ∧ z.2 = (J.card:ℝ) ∧ MatchingOpt p q J.card :=
  ⟨contacts_matching hp hq _, (match_result p hq).1, contacts_opt hp hq (match_result p hq).2⟩

end
end Lumii.Driver.Consensus
