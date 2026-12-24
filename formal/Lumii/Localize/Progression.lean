import Lumii.Localize.Core
import Lumii.Driver.Matching

/-!
For two identical arithmetic progressions, shifts in different fibres
are too far apart to share a closed unit ball. Within a fibre all labels
give the same shift, but each triple of labels counts separately.
-/

open Lumii.Driver.Consensus Lumii.SphereChart
namespace Lumii.Localize.Implicit
noncomputable section

variable {n : ℕ}

def progression (n : ℕ) (i : Fin n) : Space :=
  WithLp.toLp 2 ![3 * (i.val : ℝ), 0, 0]

private def site (d : ℤ) : Space :=
  WithLp.toLp 2 ![3 * (d : ℝ), 0, 0]

private theorem site_close {d e : ℤ} (h : dist (site d) (site e) ≤ 2) : d = e := by
  have h₀ := (PiLp.dist_apply_le (site d) (site e) 0).trans h
  rw [Real.dist_eq, abs_le] at h₀
  change -2 ≤ 3 * (d : ℝ) - 3 * (e : ℝ) ∧ 3 * (d : ℝ) - 3 * (e : ℝ) ≤ 2 at h₀
  have : -2 ≤ 3 * d - 3 * e ∧ 3 * d - 3 * e ≤ 2 := by exact_mod_cast h₀
  omega

private theorem progression_separated (n : ℕ) : Separated (progression n) := by
  intro i j hij
  by_contra! h
  have he : dist (site i.val) (site j.val) ≤ 2 := by
    simpa [site, progression] using h
  exact hij (Fin.ext (Int.ofNat_inj.mp (site_close he)))

private def delta (e : Fin n × Fin n) : ℤ := (e.2.val : ℤ) - e.1.val

private theorem shift_eq_site (e : Fin n × Fin n) :
    shifts (progression n) (progression n) e = site (delta e) := by
  ext i
  fin_cases i <;> simp [shifts, progression, site, delta, mul_sub]

private def fibre (n : ℕ) (d : ℤ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => delta e = d

private theorem mem_fibre (e : Fin n × Fin n) (d : ℤ) :
    e ∈ fibre n d ↔ delta e = d := by
  simp [fibre]

private theorem fibre_card (n : ℕ) (d : ℤ) : (fibre n d).card = n - d.natAbs := by
  rw [← Finset.card_range (n - d.natAbs)]
  refine Finset.card_bij (fun e _ => min e.1.val e.2.val) ?_ ?_ ?_
  · intro e he
    simp only [mem_fibre, delta, Finset.mem_range] at he ⊢
    omega
  · intro e he f hf h
    simp only [mem_fibre, delta] at he hf
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨(⟨i + (-d).toNat, by omega⟩, ⟨i + d.toNat, by omega⟩), ?_, ?_⟩
    · rw [mem_fibre]
      simp only [delta]
      omega
    · simp only
      omega

-- A nonzero displacement is indexed by its sign and its fibre size.
-- The two extra displacements ±n have empty fibres.
private abbrev Tag (n : ℕ) := Option (Bool × Fin n)

private def offset : Tag n → ℤ
  | none => 0
  | some (true, k) => (n : ℤ) - k.val
  | some (false, k) => (k.val : ℤ) - n

private theorem offset_injective (n : ℕ) : Function.Injective (offset (n := n)) := by
  rintro (_ | ⟨_ | _, i⟩) (_ | ⟨_ | _, j⟩) h <;> simp [offset] at h ⊢ <;> omega

private theorem delta_offset (e : Fin n × Fin n) : ∃ t : Tag n, delta e = offset t := by
  unfold delta
  rcases lt_trichotomy e.1.val e.2.val with h | h | h
  · exact ⟨some (true, ⟨n - (e.2.val - e.1.val), by omega⟩), by simp only [offset]; omega⟩
  · exact ⟨none, by simp [offset, h]⟩
  · exact ⟨some (false, ⟨n - (e.1.val - e.2.val), by omega⟩), by simp only [offset]; omega⟩

private def triples (t : Tag n) := (fibre n (offset t)).powersetCard 3

private theorem triples_disjoint (n : ℕ) :
    (↑(Finset.univ : Finset (Tag n)) : Set (Tag n)).PairwiseDisjoint triples := by
  intro t _ u _ hne
  refine Finset.disjoint_left.mpr fun s ht hu => ?_
  obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp ht
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have h := (mem_fibre e _).mp (hs he)
  have g := (mem_fibre e _).mp ((Finset.mem_powersetCard.mp hu).1 he)
  exact hne (offset_injective n (h.symm.trans g))

private theorem feasible_eq_triples (n : ℕ) :
    feasible (shifts (progression n) (progression n)) Finset.univ =
      (Finset.univ : Finset (Tag n)).biUnion triples := by
  classical
  ext s
  rw [feasible, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨_, hc⟩, x, hx⟩
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    obtain ⟨t, ht⟩ := delta_offset e
    refine ⟨t, Finset.mem_univ _, Finset.mem_powersetCard.mpr ⟨?_, hc⟩⟩
    intro f hf
    apply (mem_fibre f _).mpr
    refine Eq.trans (site_close ?_) ht
    rw [← shift_eq_site, ← shift_eq_site]
    exact contacts_close (t := x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx f hf⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx e he⟩)
  · rintro ⟨t, _, ht⟩
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp ht
    refine ⟨⟨Finset.subset_univ _, hc⟩, site (offset t), fun e he => ?_⟩
    rw [shift_eq_site, (mem_fibre e _).mp (hs he), dist_self]
    exact zero_le_one

private theorem signed_sum (n : ℕ) (b : Bool) :
    (∑ k : Fin n, (triples (some (b, k))).card) = n.choose 4 := by
  calc
    _ = ∑ k : Fin n, k.val.choose 3 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [triples, Finset.card_powersetCard, fibre_card]
      congr 1
      cases b <;> simp only [offset] <;> omega
    _ = ∑ k ∈ Finset.range n, k.choose 3 := Fin.sum_univ_eq_sum_range (fun k => k.choose 3) n
    _ = n.choose 4 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ n 3, add_comm]

/-- Exact number of feasible triples among all labelled pair shifts. -/
theorem progression_count (n : ℕ) :
    Separated (progression n) ∧
      count (shifts (progression n) (progression n)) = n.choose 3 + 2 * n.choose 4 := by
  refine ⟨progression_separated n, ?_⟩
  rw [count, feasible_eq_triples, Finset.card_biUnion (triples_disjoint n),
    Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, signed_sum, signed_sum, two_mul]
  simp [triples, fibre_card, offset]

end
end Lumii.Localize.Implicit
