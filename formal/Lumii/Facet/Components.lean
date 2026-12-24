import Lumii.Facet.Disks
import Lumii.Facet.Face
import Lumii.Facet.Packing

/-! Distance from an anchor to the closed face, and component counts for closed disks. -/

namespace Lumii.Facet

open Lumii.SphereChart

/-- Every point of the closed face is strictly within distance two of either anchor. -/
theorem strict_bounded {p x : Plane} (hp : ‖p‖ = 1) (hd : dist p added = 1)
    (hx : x ∈ closedRegion off) : dist p x < 2 := by
  by_contra! h
  have hsub : (2 : ℝ) ^ 2 ≤ ‖p - x‖ ^ 2 := by
    rw [← dist_eq_norm]
    exact (sq_le_sq₀ (by norm_num) dist_nonneg).mpr h
  have hx_sq : ‖x‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg x) zero_le_one).mpr hx.1
  have hpar := parallelogram_law_with_norm ℝ p x
  rw [hp] at hpar
  have hzero : ‖p + x‖ ^ 2 = 0 := by
    nlinarith only [hpar, hsub, hx_sq, sq_nonneg ‖p + x‖]
  have hanti : x = -p := eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  have hout : 1 ≤ dist x (peripheral 0) := hx.2 (some 0)
  rw [hanti] at hout
  exact (antipode_inside_peripheral_zero hp hd).not_ge hout

/-- The intersection graph of the closed unit disks, with distinct labels as vertices. -/
def diskGraph {ι : Type} (c : ι → Plane) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ x : Plane, dist x (c i) ≤ 1 ∧ dist x (c j) ≤ 1
  symm := ⟨fun _ _ ⟨hne, x, hi, hj⟩ => ⟨hne.symm, x, hj, hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem diskGraph_adj_iff {ι : Type} {c : ι → Plane} {i j : ι} :
    (diskGraph c).Adj i j ↔ i ≠ j ∧ dist (c i) (c j) ≤ 2 := by
  constructor
  · rintro ⟨hne, x, hi, hj⟩
    refine ⟨hne, (dist_triangle (c i) x (c j)).trans ?_⟩
    rw [dist_comm (c i) x]
    linarith only [hi, hj]
  · rintro ⟨hne, hd⟩
    refine ⟨hne, midpoint ℝ (c i) (c j), ?_, ?_⟩
    · rw [dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [hd]
    · rw [dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [hd]

theorem peripheral_bot : diskGraph peripheral = ⊥ := by
  ext i j
  rw [SimpleGraph.bot_adj, diskGraph_adj_iff, iff_false]
  exact fun ⟨hne, hd⟩ => (peripheral_dist_gt_two hne).not_ge hd

theorem five_components : Nat.card (diskGraph peripheral).ConnectedComponent = 5 := by
  have hb : Function.Bijective (⊥ : SimpleGraph (Fin 5)).connectedComponentMk :=
    ⟨fun _ _ h => SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.eq.mp h),
      Quot.mk_surjective⟩
  rw [peripheral_bot, ← Nat.card_eq_of_bijective _ hb, Nat.card_fin]

/-- For centers within distance two of a common point, there are at most five components. -/
theorem component_bound {ι : Type} [Fintype ι] (p : ι → Plane) (c : Plane)
    (h : ∀ i, dist (p i) c ≤ 2) : Nat.card (diskGraph p).ConnectedComponent ≤ 5 := by
  let := Fintype.ofFinite (diskGraph p).ConnectedComponent
  let rep (a : (diskGraph p).ConnectedComponent) : ι := Quot.out a
  have hrep (a : (diskGraph p).ConnectedComponent) :
      (diskGraph p).connectedComponentMk (rep a) = a := Quot.out_eq a
  rw [Nat.card_eq_fintype_card]
  apply at_most_five (fun a => p (rep a) - c)
  · intro a
    rw [← dist_eq_norm]
    exact h (rep a)
  · intro a b hne
    rw [dist_sub_right]
    by_contra! hd
    have hne' : rep a ≠ rep b := by
      intro he
      exact hne (by simpa only [hrep] using congrArg (diskGraph p).connectedComponentMk he)
    have hadj := diskGraph_adj_iff.mpr ⟨hne', hd⟩
    exact hne (by simpa only [hrep] using
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)

/-- Exactly three peripheral disks are disjoint from the added disk. -/
theorem three_f_edges :
    (Finset.univ.filter fun i : Fin 5 => 2 < dist (peripheral i) added).card = 3 := by
  have h (i : Fin 5) : 2 < dist (peripheral i) added ↔ i ∈ ({0, 1, 4} : Finset (Fin 5)) := by
    rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 2) dist_nonneg, dist_eq_norm, norm_sq_plane]
    fin_cases i <;> norm_num [peripheral, added, PiLp.sub_apply]
  have hf : (Finset.univ.filter fun i : Fin 5 => 2 < dist (peripheral i) added) = {0, 1, 4} := by
    ext i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h i
  rw [hf]
  decide

end Lumii.Facet
