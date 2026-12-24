import Lumii.Localize.Core

/-!
Use the unscaled coordinates of an experiment to state both endpoint
counts. Agreement of the counts fixes the entire family under independent
perturbations, including when a point lies on a closed boundary.
-/

open Lumii.ScoreBound
namespace Lumii.Localize
noncomputable section
open scoped Classical

variable {I : Type} [Fintype I] {D : ℕ} {r δ : ℝ} {p q : I → Point D}

def feasibleAt (p : I → Point D) (r : ℝ) : Finset (Finset I) :=
  (Finset.univ.powersetCard D).filter (fun t => ∃ x : Point D, ∀ i ∈ t, dist x (p i) ≤ r)

def scaled (p : I → Point D) (r : ℝ) (i : I) := r⁻¹ • p i

theorem scaled_dist (hr : 0 < r) (x y : Point D) :
    dist (r⁻¹ • x) (r⁻¹ • y) ≤ 1 ↔ dist x y ≤ r := by
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]

theorem scaled_feasible (p : I → Point D) (hr : 0 < r) :
    feasible (scaled p r) Finset.univ = feasibleAt p r := by
  ext S
  rw [feasible,feasibleAt,Finset.mem_filter,Finset.mem_filter]
  unfold scaled
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨x,hx⟩
    refine ⟨r • x,fun i hi => (scaled_dist hr _ _).mp ?_⟩
    rw [inv_smul_smul₀ hr.ne']
    exact hx i hi
  · rintro ⟨x,hx⟩
    exact ⟨r⁻¹ • x,fun i hi => (scaled_dist hr _ _).mpr (hx i hi)⟩

theorem scaled_count (p : I → Point D) (hr : 0 < r) :
    count (scaled p r) = (feasibleAt p r).card :=
  congrArg Finset.card (scaled_feasible p hr)

theorem feasible_shift (r : ℝ) (hmove : ∀ i, dist (p i) (q i) ≤ δ) :
    feasibleAt p r ⊆ feasibleAt q (r+δ) := by
  intro S h
  obtain ⟨hS,x,hx⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨hS,x,fun i hi =>
    (dist_triangle x (p i) (q i)).trans (add_le_add (hx i hi) (hmove i))⟩

private theorem squeeze (hmove : ∀ i, dist (p i) (q i) ≤ δ) :
    feasibleAt p (r-δ) ⊆ feasibleAt q r ∧ feasibleAt q r ⊆ feasibleAt p (r+δ) := by
  refine ⟨by simpa only [sub_add_cancel] using feasible_shift (r-δ) hmove,
    feasible_shift r (fun i => ?_)⟩
  rw [dist_comm]
  exact hmove i

theorem feasible_stable (hδ : 0 ≤ δ) (hmove : ∀ i, dist (p i) (q i) ≤ δ)
    (hend : (feasibleAt p (r-δ)).card = (feasibleAt p (r+δ)).card) :
    feasibleAt q r = feasibleAt p r := by
  obtain ⟨h₁,h₂⟩ := squeeze (r:=r) hmove
  obtain ⟨h₃,h₄⟩ := squeeze (r:=r) (p:=p) (q:=p) (fun i => (dist_self _).le.trans hδ)
  have he := Finset.eq_of_subset_of_card_le (h₁.trans h₂) hend.ge
  rw [he] at h₁ h₃
  exact (h₂.antisymm h₁).trans (h₃.antisymm h₄)

theorem count_stable (hr : 0 < r) (hδ : 0 ≤ δ) (hmove : ∀ i, dist (p i) (q i) ≤ δ)
    (hend : (feasibleAt p (r-δ)).card = (feasibleAt p (r+δ)).card) :
    count (scaled q r) = count (scaled p r) := by
  rw [scaled_count _ hr,scaled_count _ hr,feasible_stable hδ hmove hend]

end
end Lumii.Localize
