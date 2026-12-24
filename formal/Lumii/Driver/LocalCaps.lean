import Lumii.Driver.Bins
import Lumii.AnchorCoverage

/-!
For a fixed anchor and one source, a scan of all targets fills at
most one cap in each cell. The remaining zero-weight rows are harmless.
The cap depth counts all feasible pairs on the anchor sphere.
-/

open Lumii.SphereChart Lumii.Reduction

namespace Lumii.Driver.Consensus
noncomputable section
open scoped Classical InnerProductSpace

variable {n : ℕ}

def binMap : Fin 64 ≃ Bin :=
  Fintype.equivOfCardEq (by simp [Bin])

abbrev Slots := Fin 64 → CapRow 3

def vacant : Slots := fun _ => (0,0,0)
def unitCap (z : Space) : CapRow 3 := (z, ‖z‖ ^ 2 / 2, 1)

def insertCap (z : Space) (r : Slots) : Slots :=
  fun b => if memberBin z (binMap b) then unitCap z else r b

def slots (a s : Space) (q : Fin n → Space) : Slots :=
  (List.finRange n).foldl (fun r j => insertCap (q j - s - a) r) vacant

theorem slots_nonneg (a s : Space) (q : Fin n → Space) (b : Fin 64) :
    0 ≤ (slots a s q b).2.2 := by
  unfold slots
  generalize List.finRange n = L
  suffices ∀ r : Slots, 0 ≤ (r b).2.2 →
      0 ≤ (L.foldl (fun r j => insertCap (q j - s - a) r) r b).2.2 from
    this vacant le_rfl
  induction L with
  | nil => exact fun _ h => h
  | cons j L ih =>
    intro r hr
    apply ih
    simp only [insertCap]
    split
    · exact zero_le_one
    · exact hr

private theorem one_target (a s : Space) {q : Fin n → Space} (hq : Separated q)
    {i j : Fin n} {b : Bin} (hi : memberBin (q i - s - a) b)
    (hj : memberBin (q j - s - a) b) : i = j := by
  by_contra hne
  exact (hq i j hne).not_ge (by simpa only [dist_sub_right] using bin_close hi hj)

theorem filled_slot (a s : Space) {q : Fin n → Space} (hq : Separated q)
    {j : Fin n} {b : Fin 64} (h : memberBin (q j - s - a) (binMap b)) :
    slots a s q b = unitCap (q j - s - a) := by
  have loop (L : List (Fin n)) (r : Slots)
      (hr : j ∈ L ∨ r b = unitCap (q j - s - a)) :
      L.foldl (fun z k => insertCap (q k - s - a) z) r b = unitCap (q j - s - a) := by
    induction L generalizing r with
    | nil => exact hr.resolve_left (by simp)
    | cons k L ih =>
      apply ih
      by_cases hk : memberBin (q k - s - a) (binMap b)
      · have : k = j := one_target a s hq hk h
        subst k
        exact Or.inr (by simp only [insertCap, h, ↓reduceIte])
      · have hne : j ≠ k := fun he => hk (he ▸ h)
        simpa only [List.mem_cons, hne, false_or, insertCap, hk, ↓reduceIte] using hr
  exact loop _ _ (Or.inl (List.mem_finRange j))

theorem vacant_slot (a s : Space) (q : Fin n → Space) (b : Fin 64)
    (h : ∀ j, ¬memberBin (q j - s - a) (binMap b)) :
    slots a s q b = vacant b := by
  have loop (L : List (Fin n)) (r : Slots) :
      L.foldl (fun z k => insertCap (q k - s - a) z) r b = r b := by
    induction L generalizing r with
    | nil => rfl
    | cons j L ih =>
      rw [List.foldl_cons, ih]
      simp [insertCap, h]
  exact loop _ _

def contribution (r : CapRow 3) (u : Space) : ℝ := if r.2.1 ≤ ⟪r.1,u⟫_ℝ then r.2.2 else 0

private theorem bin_score (a s : Space) {q : Fin n → Space} (hq : Separated q)
    (b : Fin 64) {u : Space} (hu : ‖u‖ = 1) :
    contribution (slots a s q b) u =
      ∑ j, if memberBin (q j - s - a) (binMap b) then
        (if dist (a + u) (q j - s) ≤ 1 then (1:ℝ) else 0) else 0 := by
  by_cases h : ∃ j, memberBin (q j - s - a) (binMap b)
  · obtain ⟨j,hj⟩ := h
    rw [Finset.sum_eq_single j, filled_slot a s hq hj, ite_eq_left hj]
    · unfold contribution unitCap
      exact ite_congr (propext (dist_anchor_le_iff a (q j - s) hu).symm)
        (fun _ => rfl) (fun _ => rfl)
    · intro i _ hne
      exact ite_eq_right (fun hi => hne (one_target a s hq hi hj))
    · simp
  · push Not at h
    rw [vacant_slot a s q b h]
    simp [contribution, vacant, h]

private theorem sum_bins (a t : Space) {u : Space} (hu : ‖u‖ = 1) :
    (∑ b, if memberBin (t - a) (binMap b) then
      (if dist (a + u) t ≤ 1 then (1:ℝ) else 0) else 0) =
        if dist (a + u) t ≤ 1 then 1 else 0 := by
  by_cases h : dist (a + u) t ≤ 1
  · have hclose : ‖t - a‖ ≤ 2 := by
      rw [← dist_eq_norm]
      have hv : dist (a + u) a = 1 := by rw [dist_eq_norm,add_sub_cancel_left,hu]
      linarith only [hv,h,dist_triangle_left t a (a + u),dist_comm t (a+u),
        dist_comm a (a+u)]
    obtain ⟨b,hb⟩ := bin_cover _ hclose
    obtain ⟨k,rfl⟩ := binMap.surjective b
    rw [Finset.sum_eq_single k, ite_eq_left hb]
    · intro l _ hne
      exact ite_eq_right (fun hl => hne (binMap.injective (bin_unique hl hb)))
    · simp
  · simp [h]

def localRow (p q : Fin n → Space) (a : Space) (e : Fin n × Fin 64) :=
  slots a (p e.1) q e.2

theorem local_score (p : Fin n → Space) {q : Fin n → Space} (hq : Separated q)
    (a : Space) {u : Space} (hu : ‖u‖ = 1) :
    let c := localRow p q a
    caps (fun e => (c e).1) (fun e => (c e).2.1) (fun e => (c e).2.2) u =
      ((contacts p q (a + u)).card : ℝ) := by
  change (∑ e, contribution (localRow p q a e) u) = _
  have count : ((contacts p q (a + u)).card : ℝ) =
      ∑ e, if dist (a + u) (shifts p q e) ≤ 1 then (1:ℝ) else 0 := by
    rw [contacts, ← Finset.sum_filter]
    simp
  rw [count, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [localRow, bin_score a (p i) hq _ hu]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => sum_bins a (q j - p i) hu

end
end Lumii.Driver.Consensus
