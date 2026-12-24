import Lumii.Localize.QuotaPlane
import Lumii.Localize.QuotaSphere
import Lumii.Localize.OfferChart

open scoped InnerProductSpace
open Lumii.Reduction Lumii.SphereChart

namespace Lumii.Localize.Profile

noncomputable section

variable {ι : Type} [Fintype ι]

def placeProfile (L : List ι) : (d : ℕ) → (ι → Vec (d+2)) → (ι → ℝ) →
    (ι → Bool) → Vec (d+2) → Search ι (Vec (d+2))
  | 0, p, r, s, z => planeProfile L p r s z
  | d+1, p, r, s, z =>
    .loop (.probe z (fun i => ballHit (p i) (r i) (s i) z)) L fun i =>
      (sphereProfile L d (anchorA p r s i) (anchorB p r s i) ((2 * r i) • (z - p i))).map
        (atSphere (p i) (r i))

theorem place_complete (L : List ι) (hL : ∀ i, i ∈ L) (d : ℕ) (p : ι → Vec (d+2))
    (r : ι → ℝ) (s : ι → Bool) (z : Vec (d+2)) (w : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hw : ∀ i, 0 ≤ w i) :
    Complete (placeProfile L d p r s z) w (fun _ => True) (balls p r s w)
      (fun x => dist x z ^ 2) := by
  cases d with
  | zero => exact plane_complete L hL p r s z w hr hw
  | succ d =>
    have child (i : ι) :=
      sphere_complete L hL d (anchorA p r s i) (anchorB p r s i) w ((2 * r i) • (z - p i)) hw
    rw [placeProfile]
    constructor
    · intro u hu
      rw [Seen] at hu
      rcases hu with hu | ⟨i, _, hu⟩
      · rw [Seen] at hu
        subst u
        exact ⟨trivial, le_rfl⟩
      · rw [seen_map] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        obtain ⟨hn, hs⟩ := (child i).1 v hv
        refine ⟨trivial, ?_⟩
        simp only [retag, balls_atSphere _ _ p r s w hr hn]
        exact hs
    · intro x _
      rcases ball_boundary p r s x z with h | ⟨i, y, hdist, hi, hkeep⟩
      · refine ⟨(z, balls p r s w z), ?_, balls_mono hw h, by simp⟩
        rw [Seen]
        exact Or.inl rfl
      · obtain ⟨u, hu, rfl⟩ := atSphere_onto hi
        obtain ⟨v, hv, hs, hc⟩ := (child i).2 u hu
        obtain ⟨hn, _⟩ := (child i).1 v (seen_weaken hv)
        refine ⟨retag (atSphere (p i) (r i)) v, ?_, (balls_mono hw hkeep).trans ?_, ?_⟩
        · rw [Seen]
          exact Or.inr ⟨i, hL i, (seen_map _ _ _ _ _).mpr ⟨v, hv, rfl⟩⟩
        · rw [balls_atSphere _ _ p r s w hr hu]
          exact hs
        · refine le_trans ?_ ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr hdist)
          simp only [retag, sphere_distance _ _ _ hn, sphere_distance _ _ _ hu]
          exact sub_le_sub_left (neg_le_neg_iff.mp hc) _

def hitCount {E : Type} [MetricSpace E] (p : ι → E) (r : ι → ℝ) (s : ι → Bool) (x : E) :
    ℕ := by
  classical
  exact (Finset.univ.filter fun i => ballHit (p i) (r i) (s i) x).card

theorem place_dominates (L : List ι) (hL : ∀ i, i ∈ L) (d : ℕ) (p : ι → Vec (d+2))
    (r : ι → ℝ) (s : ι → Bool) (z : Vec (d+2)) (hr : ∀ i, 0 ≤ r i) :
    Dominates (hitCount p r s) (fun x => dist x z ^ 2)
      (natOffers (placeProfile L d p r s z).compile (fun _ => 1)) := by
  have hcount : balls p r s (fun _ => 1) = fun x => (hitCount p r s x : ℝ) := by
    classical
    funext x
    exact Finset.sum_boole (fun i => ballHit (p i) (r i) (s i) x) Finset.univ
  apply Complete.dominates
  simpa only [Nat.cast_one, hcount] using
    place_complete L hL d p r s z (fun _ => 1) hr (fun _ => zero_le_one)

end
end Lumii.Localize.Profile
