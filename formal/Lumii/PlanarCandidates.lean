import Lumii.CircleGrouping
import Lumii.PlanarContacts
import Lumii.PlanarFrontier

/-!
A finite reference solver on weighted closed disks and exteriors. Its
candidates are generated from the data before they are scored. This is
the direct search, not the quadratic-time cutting algorithm.
-/

open Lumii.SphereChart Lumii.SpatialCoverage

namespace Lumii.PlanarCandidates

/-- Include the origin even when the family is empty. -/
noncomputable def witnesses (S : Finset (Plane × ℝ)) : Finset Plane := by
  classical
  exact insert 0 (S.image rightMark ∪ S.biUnion (fun k => S.biUnion (pairPoints k)))

/-- A coarse bound allowing both orders of each pair. This is a candidate
count, not a time or storage bound for a Lean implementation. -/
theorem card_witnesses_le (S : Finset (Plane × ℝ)) :
    (witnesses S).card ≤ 1 + S.card + 2 * S.card ^ 2 := by
  classical
  have hi (k) : (S.biUnion (pairPoints k)).card ≤ S.card * 2 := calc
    _ ≤ ∑ l ∈ S, (pairPoints k l).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ S, 2 := Finset.sum_le_sum fun l _ => card_pairPoints_le k l
    _ = _ := by simp
  have ho : (S.biUnion (fun k => S.biUnion (pairPoints k))).card ≤ S.card * (S.card * 2) := calc
    _ ≤ ∑ k ∈ S, (S.biUnion (pairPoints k)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ S, S.card * 2 := Finset.sum_le_sum fun k _ => hi k
    _ = _ := by simp
  unfold witnesses
  apply (Finset.card_insert_le _ _).trans
  have hu := Finset.card_union_le (S.image rightMark) (S.biUnion (fun k => S.biUnion (pairPoints k)))
  have hm : (S.image rightMark).card ≤ S.card := Finset.card_image_le
  exact (Nat.add_le_add_right (hu.trans (Nat.add_le_add hm ho)) 1).trans_eq (by ring)

/-- Every attainable closed-side pattern is retained by some generated point.
Additional satisfied sides are allowed at the witness. -/
theorem exists_witness_retaining (S : Finset (Plane × ℝ)) (hpos : ∀ k ∈ S, 0 < k.2) (x : Plane) :
    ∃ y ∈ witnesses S, Retains S x y := by
  classical
  obtain ⟨y, hy, h⟩ := exists_feature_retaining S hpos rightMark
    (fun k hk => rightMark_on k (hpos k hk)) x
  refine ⟨y, ?_, hy⟩
  rcases h with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, l, hl, hn, h₁, h₂⟩
  · simp [witnesses]
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨k, hk, Finset.mem_biUnion.mpr ⟨l, hl, mem_pairPoints_of_on hn h₁ h₂⟩⟩))

theorem score_le_of_retains (G : GroupedCircles) {x y : Plane} (h : Retains G.supports x y) :
    G.score x ≤ G.score y := by
  classical
  unfold GroupedCircles.score
  apply Finset.sum_le_sum
  intro k hk
  obtain ⟨hin, hout⟩ := h k hk
  apply Nat.add_le_add
  · by_cases hx : ‖x - k.1‖ ^ 2 ≤ k.2
    · simp [hx, hin hx]
    · simp [hx]
  · by_cases hx : k.2 ≤ ‖x - k.1‖ ^ 2
    · simp [hx, hout hx]
    · simp [hx]

/-- Scan the finite list with the supplied scoring function. Enumeration
order can break ties; the optimum score does not depend on it. -/
noncomputable def bestOn {α : Type*} [LinearOrder α] (S : Finset (Plane × ℝ))
    (f : Plane → α) : Plane := ((witnesses S).toList.argmax f).getD 0

private theorem finite_best {α : Type*} [LinearOrder α] (S : Finset (Plane × ℝ)) (f : Plane → α) :
    bestOn S f ∈ witnesses S ∧ ∀ y ∈ witnesses S, f y ≤ f (bestOn S f) := by
  classical
  let L := (witnesses S).toList
  have hz : (0 : Plane) ∈ L := by simp [L, witnesses]
  cases h : L.argmax f with
  | none =>
    have hn := List.argmax_eq_none.mp h
    simp [hn] at hz
  | some p =>
    have hp : p ∈ L.argmax f := by simp [h]
    have he : bestOn S f = p := by change (L.argmax f).getD 0 = p; simp [h]
    rw [he]
    exact ⟨Finset.mem_toList.mp (List.argmax_mem hp),
      fun y hy => List.le_of_mem_argmax (Finset.mem_toList.mpr hy) hp⟩

/-- Select a highest-scoring member of the explicit finite witness set. -/
noncomputable def solve (G : GroupedCircles) : Plane := bestOn G.supports G.score

theorem solve_spec (G : GroupedCircles) :
    solve G ∈ witnesses G.supports ∧ ∀ x, G.score x ≤ G.score (solve G) := by
  obtain ⟨hm, hb⟩ := finite_best G.supports G.score
  refine ⟨hm, fun x => ?_⟩
  obtain ⟨y, hy, hr⟩ := exists_witness_retaining G.supports G.positive x
  exact (score_le_of_retains G hr).trans (hb y hy)

theorem exact_on_groups : ExactOnGroups solve := fun G _ => (solve_spec G).2

/-- The manuscript also allows nonnegative real weights on each closed side. -/
noncomputable def realScore (S : Finset (Plane × ℝ)) (inside outside : Plane × ℝ → ℝ)
    (x : Plane) : ℝ :=
  ∑ k ∈ S, ((if ‖x - k.1‖ ^ 2 ≤ k.2 then inside k else 0) +
      (if k.2 ≤ ‖x - k.1‖ ^ 2 then outside k else 0))

theorem real_solver_spec (S : Finset (Plane × ℝ)) (hpos : ∀ k ∈ S, 0 < k.2)
    (inside outside : Plane × ℝ → ℝ) (hn : ∀ k ∈ S, 0 ≤ inside k ∧ 0 ≤ outside k) :
    let f := realScore S inside outside
    bestOn S f ∈ witnesses S ∧ ∀ x, f x ≤ f (bestOn S f) := by
  let f := realScore S inside outside
  obtain ⟨hm, hb⟩ := finite_best S f
  refine ⟨hm, fun x => ?_⟩
  obtain ⟨y, hy, hr⟩ := exists_witness_retaining S hpos x
  refine le_trans ?_ (hb y hy)
  apply Finset.sum_le_sum
  intro k hk
  obtain ⟨hin, hout⟩ := hr k hk
  apply add_le_add
  · by_cases hx : ‖x - k.1‖ ^ 2 ≤ k.2
    · simp [hx, hin hx]
    · by_cases hy' : ‖y - k.1‖ ^ 2 ≤ k.2 <;> simp [hx, hy', (hn k hk).1]
  · by_cases hx : k.2 ≤ ‖x - k.1‖ ^ 2
    · simp [hx, hout hx]
    · by_cases hy' : k.2 ≤ ‖y - k.1‖ ^ 2 <;> simp [hx, hy', (hn k hk).2]

/-- Plug the finite solver into the 3D reduction, with no assumption about
an outside planar or spherical solver. -/
theorem place_spec {ι : Type*} [Fintype ι] (p : ι → Space) :
    let r := place (fun F => solve (group F)) p
    r.count = r.indices.card ∧ (∀ j, j ∈ r.indices ↔ dist r.center (p j) ≤ 1) ∧
      ∀ y : Space, (Finset.univ.filter fun j => dist y (p j) ≤ 1).card ≤ r.count :=
  place_grouped_spec solve exact_on_groups p

end Lumii.PlanarCandidates
