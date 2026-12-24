import Lumii.Localize.CostDisk
import Lumii.Localize.OfferModel

namespace Lumii.Localize.Profile

open Lumii.Reduction Lumii.SphereChart

noncomputable section

variable {ι : Type} [Fintype ι]

def diskMark (p : ι → Plane) (r : ι → ℝ) (z : Plane) : Option ι → Plane
  | none => z
  | some i => diskPeak (p i) (r i) z

def planeProfile (L : List ι) (p : ι → Plane) (r : ι → ℝ) (s : ι → Bool)
    (z : Plane) : Search ι Plane :=
  .loop (.planar (planeChart p r s)) (none :: L.map some) fun i =>
    .probe (diskMark p r z i) (fun j => ballHit (p j) (r j) (s j) (diskMark p r z i))

open private planeChart_score from Lumii.Reduction.PlaneBase

theorem plane_complete (L : List ι) (hL : ∀ i, i ∈ L) (p : ι → Plane) (r : ι → ℝ)
    (s : ι → Bool) (z : Plane) (w : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i) :
    Complete (planeProfile L p r s z) w (fun _ => True) (balls p r s w)
      (fun x => dist x z ^ 2) := by
  classical
  constructor
  · intro u hu
    rw [planeProfile, Seen] at hu
    rcases hu with hu | ⟨i, _, hu⟩
    · rw [Seen] at hu
      obtain ⟨x, _, rfl⟩ := hu
      refine ⟨trivial, ?_⟩
      change (planeChart p r s).score w x ≤ balls p r s w x
      rw [planeChart_score p r s w hr, balls]
      refine Finset.sum_le_sum fun i _ => ?_
      split
      · exact ite_nonneg (hw i) le_rfl
      · exact le_rfl
    · rw [Seen] at hu
      subst u
      exact ⟨trivial, le_rfl⟩
  · intro x _
    obtain ⟨y, hcost, hhits, hy⟩ := disk_descent p r s z x hr
    have hscore : balls p r s w x ≤ balls p r s w y := balls_mono hw hhits
    have hprobe (i : Option ι) (hi : y = diskMark p r z i) :
        ∃ u, Seen true w (planeProfile L p r s z) u ∧
          balls p r s w x ≤ u.2 ∧ dist u.1 z ^ 2 ≤ dist x z ^ 2 := by
      have hmem : i ∈ none :: L.map some := by
        cases i with
        | none => exact List.mem_cons_self
        | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hL i, rfl⟩)
      refine ⟨(y, balls p r s w y), ?_, hscore, hcost⟩
      rw [planeProfile, Seen]
      exact Or.inr ⟨i, hmem, by subst y; rfl⟩
    rcases hy with hy | ⟨i, hy⟩ | ⟨i, j, hij, hi, hj⟩
    · exact hprobe none hy
    · exact hprobe (some i) hy
    by_cases hz : ∃ k, r k = 0 ∧ y = p k
    · obtain ⟨k, hk, hky⟩ := hz
      apply hprobe (some k)
      simpa only [diskMark, hk, diskPeak_zero] using hky
    have hpos (k : ι) (hk : dist y (p k) = r k) : 0 < r k := by
      refine lt_of_le_of_ne (hr k) ?_
      intro he
      exact hz ⟨k, he.symm, dist_eq_zero.mp (hk.trans he.symm)⟩
    have hcross : Crossing (planeChart p r s) y := by
      refine ⟨i, j, fun he => hij (congrArg Prod.fst he), ?_, ?_⟩
      · simp only [planeChart, hpos i hi, ↓reduceIte, ← dist_eq_norm, hi]
      · simp only [planeChart, hpos j hj, ↓reduceIte, ← dist_eq_norm, hj]
    have hexact : (planeChart p r s).score w y = balls p r s w y := by
      have hn (k : ι) : ¬ ((r k = 0 ∧ y = p k) ∧ s k = true) := fun h => hz ⟨k, h.1⟩
      simp only [planeChart_score p r s w hr, hn, ↓reduceIte, balls]
    refine ⟨(y, balls p r s w y), ?_, hscore, hcost⟩
    rw [planeProfile, Seen]
    exact Or.inl ⟨y, fun _ => hcross, by rw [hexact]; rfl⟩

end
end Lumii.Localize.Profile
