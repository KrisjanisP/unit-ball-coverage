import Lumii.PlaneCut.Ownership
import Lumii.PlaneCut.Pairs
import Lumii.PlaneCut.Cost

/-!
From the local split estimates to global bounds on a depth-first traversal.
The hypotheses concern one split, one invocation's work or one retained
frame. In particular there is no assumption on total cells at any level.
-/

open Lumii.SphereChart

namespace Lumii.PlaneCut
noncomputable section

variable {ι : Type*} {P : Plan ι} {S : Finset Key} {ρ t : ℝ} {root i : ι} {J j : ℕ}

def Plan.load (P : Plan ι) (S : Finset Key) (i : ι) := (conflicts S (P.cell i)).card

/-- The starting list is the actual root conflict list. Thereafter
`conflicts_nested` identifies the next list at every recursive descent. -/
theorem root_conflicts (T : Set Plane) (hp : ∀ k ∈ S, 0 < k.2)
    (hencl : ∀ k ∈ S, ∀ x : Plane, ‖x - k.1‖ ^ 2 ≤ k.2 → x ∈ T) :
    conflicts S T = S := by
  classical
  apply Finset.Subset.antisymm conflicts_subset
  intro k hk
  have hr := PlanarCandidates.rightMark_on k (hp k hk)
  exact Finset.mem_filter.mpr ⟨hk, _, hencl k hk _ hr.le, hr⟩

/-- `b` is the threshold at the destination level. At or below it a
carry suffices. For a larger list use the two bounds from the local split. -/
structure LocalBudget (P : Plan ι) (S : Finset Key) (ρ t b : ℝ) (i : ι) : Prop where
  small : (P.load S i : ℝ) ≤ b → (P.children i).length ≤ 1
  shrink : b < (P.load S i : ℝ) → ∀ c ∈ P.children i,
    (P.load S c : ℝ) < (P.load S i : ℝ) / ρ
  count : b < (P.load S i : ℝ) → ((P.children i).length : ℝ) ≤
    32 * (1 + t + 4 * t^2 *
      (4 * unorderedPairCount (conflicts S (P.cell i)) (P.cell i) /
        (P.load S i : ℝ)^2 + 1 / (16 * ρ)))

structure Schedule (P : Plan ι) (S : Finset Key) (root : ι) (J : ℕ) (ρ t : ℝ) : Prop where
  ready : Ready P J root
  size : 0 < S.card
  ratio : 2 ≤ ρ
  draws : 0 ≤ t
  coefficient : 32 * (1 + t + t^2 / (4*ρ)) ≤ ρ^2 / 2
  lower : ρ^J ≤ (S.card : ℝ)
  upper : (S.card : ℝ) < ρ^(J+1)
  step : ∀ j < J, ∀ i ∈ P.level root j,
    LocalBudget P S ρ t ((S.card : ℝ) / ρ^(j+1)) i

theorem Schedule.level_load (h : Schedule P S root J ρ t) (hj : j ≤ J)
    (hi : i ∈ P.level root j) :
    (P.load S i : ℝ) ≤ (S.card : ℝ) / ρ^j := by
  induction j generalizing i with
  | zero =>
    simp only [pow_zero, div_one, Nat.cast_le]
    exact Finset.card_le_card conflicts_subset
  | succ j ih =>
    obtain ⟨a, ha, hi⟩ := List.mem_flatMap.mp hi
    rcases le_or_gt (P.load S a : ℝ) ((S.card : ℝ) / ρ^(j+1)) with small | large
    · have sub := (split_level h.ready hj ha).sub hi
      have hle : P.load S i ≤ P.load S a := by
        unfold Plan.load
        rw [← conflicts_nested sub]
        exact Finset.card_le_card conflicts_subset
      exact (Nat.cast_le.mpr hle).trans small
    · refine ((h.step j hj a ha).shrink large i hi).le.trans ?_
      rw [pow_succ, ← div_div]
      exact div_le_div_of_nonneg_right (ih (by omega) ha) (by linarith [h.ratio])

theorem Schedule.leaf_load (h : Schedule P S root J ρ t) (hi : i ∈ P.level root J) :
    (P.load S i : ℝ) < ρ :=
  Cost.terminal_size ρ S.card J _ h.ratio h.upper (h.level_load le_rfl hi)

private theorem pair_mono (T : Set Plane) (F : Finset Key) (hs : F ⊆ S) :
    unorderedPairCount F T ≤ unorderedPairCount S T := by
  classical
  have sub : pairs F T ⊆ pairs S T := by
    intro p hp
    obtain ⟨hab, h⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs ha, hs hb⟩, h⟩
  unfold unorderedPairCount
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card sub)) (by norm_num)

private theorem child_charge (h : Schedule P S root J ρ t) (hj : j < J)
    (hi : i ∈ P.level root j) :
    ((P.children i).length : ℝ) ≤ ρ^2/2 +
      512 * t^2 * unorderedPairCount S (P.cell i) / ((S.card : ℝ) / ρ^(j+1))^2 := by
  let b := (S.card : ℝ) / ρ^(j+1)
  have hr : 0 < ρ := by linarith [h.ratio]
  have hm : 0 < (S.card : ℝ) := Nat.cast_pos.mpr h.size
  have hb : 0 < b := div_pos hm (pow_pos hr _)
  have hn (F : Finset Key) : 0 ≤ unorderedPairCount F (P.cell i) := by
    unfold unorderedPairCount
    positivity
  have hs := h.step j hj i hi
  rcases le_or_gt (P.load S i : ℝ) b with hl | hl
  · have hl' : ((P.children i).length : ℝ) ≤ 1 := by exact_mod_cast hs.small hl
    have := hn S
    exact hl'.trans ((show (1:ℝ) ≤ ρ^2/2 by nlinarith [h.ratio]).trans
      (le_add_of_nonneg_right (by positivity)))
  · let Q := unorderedPairCount (conflicts S (P.cell i)) (P.cell i)
    have hq : 0 ≤ Q := hn _
    have hq' : Q ≤ unorderedPairCount S (P.cell i) := pair_mono _ _ conflicts_subset
    calc
      _ ≤ _ := hs.count hl
      _ = 32 * (1 + t + t^2 / (4*ρ)) + 512 * t^2 * Q / (P.load S i : ℝ)^2 := by
        dsimp [Q]
        ring
      _ ≤ _ := add_le_add h.coefficient
        (div_le_div₀ (by have := hn S; positivity)
          (mul_le_mul_of_nonneg_left hq' (by positivity)) (sq_pos_of_pos hb)
          (pow_le_pow_left₀ hb.le hl.le 2))

theorem Schedule.next_level (h : Schedule P S root J ρ t) (hj : j < J) :
    ((P.level root (j+1)).length : ℝ) ≤
      512 * t^2 * (ρ^(j+1))^2 + ρ^2/2 * (P.level root j).length := by
  classical
  obtain ⟨hd, hn⟩ := level_disjoint h.ready hj.le
  let L := P.level root j
  have dis : Set.PairwiseDisjoint (↑L.toFinset : Set ι) P.cell := by
    intro a ha b hb hab
    let _ : Std.Symm (fun a b => Disjoint (P.cell a) (P.cell b)) := ⟨fun _ _ h => h.symm⟩
    exact hd.forall (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
  have hs := one_level_count S L.toFinset P.cell dis (fun a => (P.children a).length)
    ρ t j h.size h.ratio h.draws (fun _ ha => child_charge h hj (List.mem_toFinset.mp ha))
  rw [List.sum_toFinset _ hn, List.toFinset_card_of_nodup hn] at hs
  rw [Plan.level, List.length_flatMap, Nat.cast_list_sum, List.map_map]
  exact hs

/-- The charge for one cell includes the local split, all new features,
conflict tests and offset scans, or the complete leaf search. -/
theorem Schedule.quadratic (h : Schedule P S root J ρ t)
    (cost : ι → ℝ) (B : ℝ) (β : ℕ) (hB : 0 ≤ B)
    (hc : ∀ j ≤ J, ∀ i ∈ P.level root j, cost i ≤
      B * ((P.load S i : ℝ)+1) * (1 + Real.log ((P.load S i : ℝ)+1))^β) :
    P.dfsWork cost J root ≤
      ((2 * (512*t^2) + 1) * (B * (2 * (1 + 2 * Real.log ρ)^β)) *
        ρ * Cost.workSeries ρ β) * (S.card : ℝ)^2 := by
  let cells := fun j => if j ≤ J then P.level root j else []
  have eq (j) (hj : j ≤ J) : cells j = P.level root j := by simp [cells, hj]
  rw [dfsWork_eq_levels]
  have same : ∑ j ∈ Finset.range (J+1), ((P.level root j).map cost).sum =
      ∑ j ∈ Finset.range (J+1), ((cells j).map cost).sum :=
    Finset.sum_congr rfl fun j hj => by rw [eq j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  rw [same]
  apply Cost.log_work_bound ρ S.card (512*t^2) B J β cells (P.load S) cost
    h.ratio (by exact_mod_cast h.size) h.lower h.upper (by positivity) hB
  · simp [cells, Plan.level]
  · intro j
    by_cases hj : j < J
    · rw [eq _ hj, eq _ hj.le]
      exact h.next_level hj
    · rw [show cells (j+1) = [] by simp [cells, show ¬j+1 ≤ J by omega]]
      simp only [List.length_nil, Nat.cast_zero]
      positivity
  · intro j hj
    rw [eq j hj]
    exact fun _ hi => h.level_load hj hi
  · intro j hj
    rw [eq j hj]
    exact hc j hj

/-- A frame pays for all pending siblings, the parent record, local scratch
and its running answer. Concurrent descendants use the maximum, not the sum. -/
def Plan.peak (P : Plan ι) (frame : ι → ℝ) : ℕ → ι → ℝ
  | 0, i => frame i
  | n+1, i => frame i + (P.children i).foldr (fun c z => max (P.peak frame n c) z) 0

private theorem fold_max_le (L : List ι) (f : ι → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hf : ∀ i ∈ L, f i ≤ b) : L.foldr (fun c z => max (f c) z) 0 ≤ b := by
  induction L with
  | nil => exact hb
  | cons a L ih => exact max_le (hf _ (by simp)) (ih fun i hi => hf i (by simp [hi]))

theorem Schedule.linear (h : Schedule P S root J ρ t)
    (frame : ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ j ≤ J, ∀ i ∈ P.level root j, frame i ≤ B * (1 + (P.load S i : ℝ))) :
    P.peak frame J root ≤ 4 * B * S.card := by
  have hr : 0 < ρ := by linarith [h.ratio]
  let m := (S.card : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr h.size
  have aux (n j : ℕ) (idx : j+n = J) (i : ι) (hi : i ∈ P.level root j) :
      P.peak frame n i ≤ 4 * B * (m / ρ^j) := by
    induction n generalizing i j
    all_goals
      have hj : j ≤ J := by omega
      have h1 : 1 ≤ m / ρ^j := (le_div_iff₀ (pow_pos hr _)).mpr (by
        rw [one_mul]
        exact (pow_le_pow_right₀ (by linarith [h.ratio]) hj).trans h.lower)
      have hf' : frame i ≤ 2 * B * (m / ρ^j) := by
        refine (hf j hj i hi).trans ?_
        have ha : (P.load S i : ℝ) ≤ m / ρ^j := h.level_load hj hi
        nlinarith [mul_le_mul_of_nonneg_left (show 1 + (P.load S i : ℝ) ≤
          2 * (m / ρ^j) by linarith) hB]
      rw [Plan.peak]
    case zero => nlinarith [mul_nonneg hB (show 0 ≤ m / ρ^j by positivity)]
    case succ n ih =>
      have hc : ∀ c ∈ P.children i, P.peak frame n c ≤ 2 * B * (m / ρ^j) := by
        intro c hc
        refine (ih (j+1) (by omega) c (List.mem_flatMap.mpr ⟨i, hi, hc⟩)).trans ?_
        rw [pow_succ, ← div_div, ← mul_div_assoc]
        apply (div_le_iff₀ hr).mpr
        nlinarith [mul_le_mul_of_nonneg_left h.ratio
          (show 0 ≤ B * (m / ρ^j) by positivity)]
      refine (add_le_add hf' (fold_max_le _ _ _ (by positivity) hc)).trans_eq ?_
      ring
  simpa [m] using aux J 0 (by simp) root (by simp [Plan.level])

end
end Lumii.PlaneCut
