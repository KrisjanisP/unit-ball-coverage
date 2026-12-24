import Lumii.Localize.Leaves
import Lumii.Localize.Winners
import Lumii.Localize.Snap
import Lumii.Localize.Neighbours
import Lumii.Driver.Matching

/-!
Snapping the target down adds at most one to each coordinate span.
Scaling by two thirds restores the closed window cutoff for contacts.
-/

open Lumii.ScoreBound Lumii.Driver.Consensus Lumii.SphereChart
namespace Lumii.Localize.Implicit
noncomputable section

variable {n : ℕ} (p q B : Fin n → Space)

def keys (p B : Fin n → Space) (e : Fin n × Fin n) : Space :=
  ((2 : ℝ) / 3) • shifts p B e

private theorem keys_bounds (hc : ∀ i j, B i j ≤ q i j ∧ q i j ≤ B i j + 1)
    (e : Fin n × Fin n) (j : Fin 3) :
    3 / 2 * keys p B e j ≤ shifts p q e j ∧
      shifts p q e j ≤ 3 / 2 * keys p B e j + 1 := by
  simp only [keys, shifts, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
  constructor <;> linarith only [(hc e.2 j).1, (hc e.2 j).2]

theorem keys_cover (hc : ∀ i j, B i j ≤ q i j ∧ q i j ≤ B i j + 1)
    (L : List (Fin n × Fin n)) (ha : ∀ e, e ∈ L) (x : Space)
    (hne : (contacts p q x).Nonempty) :
    ∃ X ∈ family (keys p B) L, ∀ e ∈ contacts p q x, e ∈ X := by
  refine family_cover_span _ _ _ hne (fun e _ => ha e) fun j e he f hf => ?_
  have h := (PiLp.dist_apply_le (shifts p q e) (shifts p q f) j).trans (contacts_close he hf)
  rw [Real.dist_eq, abs_le] at h
  linarith only [h.2, (keys_bounds p q B hc e j).1, (keys_bounds p q B hc f j).2]

theorem keys_box (hc : ∀ i j, B i j ≤ q i j ∧ q i j ≤ B i j + 1)
    (L : List (Fin n × Fin n)) {X} (hx : X ∈ family (keys p B) L) :
    boxedSide 7 (shifts p q) X.toFinset := by
  intro j
  obtain ⟨a, ha⟩ := (family_box (by decide) (keys p B) L hx).2 j
  refine ⟨3 / 2 * a, fun e he => ?_⟩
  obtain ⟨hl, hu⟩ := ha e (by simpa only [List.mem_toFinset] using he)
  obtain ⟨hl', hu'⟩ := keys_bounds p q B hc e j
  simp only [Nat.cast_ofNat]
  constructor <;> linarith only [hl, hu, hl', hu']

theorem keys_bill :
    ∃ C : ℕ, 0 < C ∧ ∀ {n : ℕ} (p q B : Fin n → Space),
      (∀ i j, B i j ≤ q i j ∧ q i j ≤ B i j + 1) →
      ∀ L : List (Fin n × Fin n), L.Nodup →
        bill 3 (family (keys p B) L) ≤ C * (n^2 + count (shifts p q)) := by
  obtain ⟨C, hC, bound⟩ := bill_by_boxes 7 3 (by decide)
  refine ⟨C, hC, ?_⟩
  intro n p q B hc L hn
  rw [show n^2 = Fintype.card (Fin n × Fin n) by simp [sq]]
  refine bound (shifts p q) (keys p B) L hn fun X hx j => ?_
  obtain ⟨a, ha⟩ := keys_box p q B hc L hx j
  exact ⟨a, fun e he => ha e (by simpa only [List.mem_toFinset] using he)⟩

theorem pair_count (hp : Separated p) (hq : Separated q) :
    count (shifts p q) ≤ n^2 * ((13^3*n)^2) := by
  have cap (x : Space) : (captured (shifts p q) x).card ≤ n := by
    change (contacts p q x).card ≤ n
    rw [← Finset.card_image_of_injOn (contacts_matching hp hq x).1]
    simpa only [Fintype.card_fin] using Finset.card_le_univ ((contacts p q x).image Prod.fst)
  have h := count_cap (by decide) (shifts p q) cap
  rw [Fintype.card_prod, Fintype.card_fin, ← sq] at h
  exact h

end
end Lumii.Localize.Implicit
