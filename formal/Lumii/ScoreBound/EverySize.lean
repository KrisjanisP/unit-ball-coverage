import Lumii.ScoreBound.Pads

/-!
Adding isolated rational sites preserves every largest grid range.
This gives a lower bound at each input size at least twice the dimension.
-/

open Lumii.WeightScript

namespace Lumii.ScoreBound
noncomputable section
open scoped Classical

variable {D m r : ℕ} (hD : 0 < D) (hm : 0 < m)
include hD hm

private theorem alone (x : Point D) (k : Fin r) (hk : dist x (pad D k) ≤ 1) :
    ∀ i ∈ captured (padded (m:=m) (r:=r)) x, i = Sum.inr k := by
  intro i hi
  have hi' : dist (padded i) x ≤ 1 := by
    rw [dist_comm]
    exact (mem_captured ..).mp hi
  have h := (dist_triangle (padded i) x (pad D k)).trans
    (add_le_add hi' hk)
  rcases i with i|l
  · have hfar := pad_far hD hm i k
    change dist (site i) (pad D k) ≤ 1 + 1 at h
    linarith
  · by_cases he : l = k
    · rw [he]
    have hfar := pads_far hD l k he
    change dist (pad D l) (pad D k) ≤ 1 + 1 at h
    linarith

omit hD hm in
private theorem no_pads (x : Point D) (h : ∀ k : Fin r, ¬ dist x (pad D k) ≤ 1) :
    captured (padded (m:=m) (r:=r)) x =
      (captured (site (m:=m)) x).map Function.Embedding.inl := by
  ext i
  rw [Finset.mem_map]
  constructor
  · intro hi
    have hdist := (mem_captured ..).mp hi
    rcases i with j|k
    · exact ⟨j,(mem_captured site x j).mpr hdist,rfl⟩
    · exact (h k hdist).elim
  · rintro ⟨j,hj,rfl⟩
    exact (mem_captured ..).mpr ((mem_captured site x j).mp hj)

private theorem padded_size (x : Point D) :
    (captured (padded (m:=m) (r:=r)) x).card ≤ D*(m+1) := by
  by_cases h : ∃ k : Fin r, dist x (pad D k) ≤ 1
  · obtain ⟨k,hk⟩ := h
    have hs := alone hD hm x k hk
    exact (Finset.card_le_one.mpr (fun i hi j hj => (hs i hi).trans (hs j hj).symm)).trans
      (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  rw [no_pads x (not_exists.mp h),Finset.card_map]
  exact largest hD hm x

private theorem padded_witness (c : Choice D m) :
    captured (padded (m:=m) (r:=r)) (centre c) = (pattern c).map Function.Embedding.inl := by
  have hn : ∀ k : Fin r, ¬ dist (centre c) (pad D k) ≤ 1 := by
    intro k hk
    have hp : (pattern c).Nonempty :=
      Finset.card_pos.mp (by rw [pattern_size]; positivity)
    obtain ⟨i,hi⟩ := hp
    rw [← at_centre hD hm] at hi
    have hi' : Sum.inl i ∈ captured (padded (m:=m) (r:=r)) (centre c) :=
      (mem_captured ..).mpr ((mem_captured site _ i).mp hi)
    exact Sum.inl_ne_inr (alone hD hm _ k hk _ hi')
  rw [no_pads _ hn,at_centre hD hm]

/-- Isolated sites leave the grid witnesses usable on every binary assignment. -/
theorem padded_bound (F : Finset (Score (Label D m ⊕ Fin r)))
    (hf : ∀ f ∈ F, Preserves f) (he : Exact (captured padded) F) : m^D ≤ F.card := by
  rw [← choice_card D m]
  exact count_forms (captured padded) (fun c => (pattern c).map Function.Embedding.inl)
    (D*(m+1)) ((Finset.map_injective _).comp pattern_injective)
    (fun c => ⟨centre c,padded_witness hD hm c⟩)
    (fun c => by rw [Finset.card_map,pattern_size]) (padded_size hD hm) F hf he

omit hm in
/-- There are exactly `N` distinct rational input sites. The restriction
applies to the final family of scores, or to the syntax of a weight script. -/
theorem every_size (N : ℕ) (hN : 2*D ≤ N) :
    let m := N / (2*D)
    let I := Label D m ⊕ Fin (N % (2*D))
    let p : I → Point D := padded
    Fintype.card I = N ∧ Function.Injective p ∧ (∀ i j, ∃ t : ℚ, p i j = (t:ℝ)) ∧
      (∀ F : Finset (Score I), (∀ f ∈ F, Preserves f) → Exact (captured p) F → m^D ≤ F.card) ∧
      ∀ P : Code (Point D) I, solves p P → m^D ≤ P.cost := by
  have hpos : 0 < N / (2*D) := Nat.div_pos hN (by positivity)
  refine ⟨?_,padded_injective hD hpos,padded_rational,padded_bound hD hpos,fun P hp => ?_⟩
  · rw [Fintype.card_sum,label_card,Fintype.card_fin,Nat.div_add_mod]
  · obtain ⟨F,hF,hf,he⟩ := script_forms _ P hp
    exact (padded_bound hD hpos F hf he).trans hF

end
end Lumii.ScoreBound
