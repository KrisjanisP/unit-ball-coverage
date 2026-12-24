import Lumii.PlaneCut.Select
import Lumii.PlaneCut.Draws
import Lumii.PlaneCut.Transfer
import Lumii.PlaneCut.Boundary

/-!
Use the compressed pool to select the actual sample for a parent.
The padded measure is proof data. Selection reads only the compressed
measure, its catalogue, and the meeting predicate on the small pool.
-/

open Lumii.SphereChart

namespace Lumii.PlaneCut
noncomputable section
open scoped Classical

structure Sketch where
  pool : Finset Key
  weight : Weight
  catalogue : Finset (Set Key)

def Sketch.heavy (A : Sketch) (ρ : ℕ) :=
  A.catalogue.filter fun U => 1 / (4 * (ρ : ℝ)) < Sample.mass A.pool A.weight U

def Sketch.choose (A : Sketch) (T : Set Plane) (ρ j : ℕ) : Finset Key :=
  if h : A.pool.Nonempty then
    (Sample.draws A.pool h A.weight (meet T) (A.heavy ρ) (4*ρ*j)).toFinset
  else ∅

/-- Approximation requires two families of *individual* rim queries.
`valid` specifies the shapes for which traces must be listed. -/
structure Approximates (A : Sketch) (F : Finset Key) (T : Set Plane)
    (valid : Set Plane → Prop) (ρ j : ℕ) (μ : Weight) : Prop where
  pool : A.pool ⊆ F
  nonempty : A.pool.Nonempty
  sparse : ∀ k ∈ F, k ∉ A.pool → A.weight k = 0
  positive : ∀ k ∈ F, 0 ≤ A.weight k
  sum : ∑ k ∈ A.pool, A.weight k = 1
  budget : 4 * A.catalogue.card < 2 ^ j
  padded : ∑ k ∈ F, μ k = 1
  low : ∀ k ∈ F, 1 / (2 * (F.card : ℝ)) ≤ μ k
  high : ∀ k ∈ F, μ k ≤ 2 / (F.card : ℝ)
  contact : ∀ k ∈ F, |row F T μ k - row F T A.weight k| ≤ 1 / (16 * (ρ : ℝ))
  cell : ∀ U, valid U → U ⊆ T →
    |(∑ k ∈ conflicts F U, μ k) - (∑ k ∈ conflicts F U, A.weight k)| ≤ 1 / (16 * (ρ : ℝ))
  trace : ∀ U, valid U → U ⊆ T → ∃ E ∈ A.catalogue,
    ∀ k ∈ A.pool, k ∈ E ↔ k ∈ conflicts F U

variable {A : Sketch} {F : Finset Key} {T : Set Plane} {valid : Set Plane → Prop}
    {ρ j : ℕ} {μ : Weight}

private theorem Approximates.rate_eq (h : Approximates A F T valid ρ j μ) :
    Sample.rate A.pool A.weight (meet T) = delta F T A.weight := by
  unfold Sample.rate delta
  congr 1
  refine Eq.trans ?_ (Finset.sum_subset (f := fun k => A.weight k * row F T A.weight k)
    h.pool (fun k hk hm => by rw [h.sparse k hk hm, zero_mul]))
  refine Finset.sum_congr rfl fun k _ => congrArg (A.weight k * ·) ?_
  unfold Sample.mass row
  refine Finset.sum_subset (fun u hu => ?_) ?_
  · obtain ⟨hu, hr⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨h.pool hu, hr⟩
  · intro u hu hn
    obtain ⟨hu, hr⟩ := Finset.mem_filter.mp hu
    exact h.sparse u hu (fun hp => hn (Finset.mem_filter.mpr ⟨hp, hr⟩))

private theorem Approximates.mass_eq (h : Approximates A F T valid ρ j μ)
    {U : Set Plane} {E : Set Key} (he : ∀ k ∈ A.pool, k ∈ E ↔ k ∈ conflicts F U) :
    Sample.mass A.pool A.weight E = ∑ k ∈ conflicts F U, A.weight k := by
  apply Finset.sum_subset
  · intro k hk
    obtain ⟨hp, hk⟩ := Finset.mem_filter.mp hk
    exact (he k hp).mp hk
  · intro k hk hn
    exact h.sparse k (conflicts_subset hk) (fun hp => hn
      (Finset.mem_filter.mpr ⟨hp, (he k hp).mpr hk⟩))

/-- This step proves both bounds for the same selected set, without
computing the number of meeting pairs in the full parent. -/
theorem Sketch.choose_spec (h : Approximates A F T valid ρ j μ) (hr : 2 ≤ ρ) (hj : 0 < j) :
    let H := A.choose T ρ j
    H ⊆ F ∧ H.card ≤ 4*ρ*j ∧
      unorderedPairCount H T ≤ 4 * ((4*ρ*j : ℕ) : ℝ)^2 *
        (4 * unorderedPairCount F T / (F.card : ℝ)^2 + 1 / (16 * (ρ : ℝ))) ∧
      ∀ U, valid U → U ⊆ T → Disjoint (conflicts F U) H →
        ((conflicts F U).card : ℝ) < (F.card : ℝ) / ρ := by
  have hw : ∀ u ∈ A.pool, 0 ≤ A.weight u := fun u hu => h.positive u (h.pool hu)
  have hk : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (h.nonempty.mono h.pool).card_pos
  have hm := Sample.miss_bound A.pool A.weight (A.heavy ρ) ρ j hw h.sum hr
    (lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Finset.card_filter_le _ _)) h.budget)
    (fun _ hu => (Finset.mem_filter.mp hu).2)
  let L := Sample.draws A.pool h.nonempty A.weight (meet T) (A.heavy ρ) (4*ρ*j)
  obtain ⟨hl, hp, hit, hz⟩ := Sample.draws_spec A.pool h.nonempty A.weight (meet T)
    (A.heavy ρ) (4*ρ*j) (by positivity) hw h.sum (meet_swap T) hm
  have sub : L.toFinset ⊆ F := fun _ hu => h.pool (hp _ (List.mem_toFinset.mp hu))
  rw [Sketch.choose, dite_eq_left h.nonempty]
  refine ⟨sub, (List.toFinset_card_le L).trans_eq hl, ?_, ?_⟩
  · have hμ : ∀ u ∈ F, 0 ≤ μ u := fun u hu => (by positivity : 0 ≤
        1 / (2 * (F.card : ℝ))).trans (h.low u hu)
    have hν : ∑ u ∈ F, A.weight u = 1 :=
      (Finset.sum_subset h.pool h.sparse).symm.trans h.sum
    have hd := delta_bound F T μ A.weight _ hk hμ h.positive h.padded hν h.high h.contact
    rw [h.rate_eq] at hz
    have hcount : (pairs L.toFinset T).card ≤ 2 * Sample.pairsIn (meet T) L := by
      have he : pairs L.toFinset T =
          (L.toFinset ×ˢ L.toFinset).filter (fun p => meet T p.1 p.2) := by
        ext p
        rw [pairs, Finset.mem_filter, Finset.mem_filter]
        rfl
      rw [he]
      exact Sample.ordered_pairs_le (meet T) (fun {x y} => (meet_swap T x y).mp)
        (fun _ hv => hv.1 rfl) L
    have hcount' : ((pairs L.toFinset T).card : ℝ) ≤
        2 * (Sample.pairsIn (meet T) L : ℝ) := by exact_mod_cast hcount
    refine le_trans ?_ (hz.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
    change ((pairs L.toFinset T).card : ℝ) / 2 ≤ (Sample.pairsIn (meet T) L : ℝ)
    linarith
  · intro U hv hu hd
    obtain ⟨E, he, same⟩ := h.trace U hv hu
    have heavy : (∑ k ∈ conflicts F U, A.weight k) > 1 / (4 * (ρ : ℝ)) →
        ¬ Disjoint (conflicts F U) L.toFinset := by
      intro large dis
      have hE : E ∈ A.heavy ρ :=
        Finset.mem_filter.mpr ⟨he, by rw [h.mass_eq same]; exact large⟩
      obtain ⟨k, hkl, hke⟩ := hit E hE
      exact Finset.disjoint_left.mp dis ((same k (hp k hkl)).mp hke) (List.mem_toFinset.mpr hkl)
    exact (child_bound F _ _ μ A.weight ρ conflicts_subset sub hd heavy
      (h.cell U hv hu) h.low hk (by exact_mod_cast hr)).2

end
end Lumii.PlaneCut
