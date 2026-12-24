import Lumii.SphereDepth
import Lumii.CapFrame
import Lumii.AnchorCoverage

/-!
The remaining solver contract is entirely planar: on indexed circles of
positive squared radius, return a point maximizing closed disk/exterior
depth. The reduction below returns a centre and the original covered labels
in three dimensions. Its choices specify witnesses, not operation costs.
-/

open Lumii.SphereChart Lumii.SphereDepth

namespace Lumii.SpatialCoverage

variable {ι : Type*} [Fintype ι]

/-- A label contributes on the boundary for either choice of side. -/
structure CircleFamily (ι : Type*) where
  active : Finset ι
  center : ι → Plane
  radiiSq : ι → ℝ
  inside : ι → Bool
  positive : ∀ i ∈ active, 0 < radiiSq i

noncomputable def CircleFamily.labels (F : CircleFamily ι) (x : Plane) : Finset ι := by
  classical
  exact F.active.filter fun i => if F.inside i then ‖x - F.center i‖ ^ 2 ≤ F.radiiSq i
    else F.radiiSq i ≤ ‖x - F.center i‖ ^ 2

def ExactOnCircles (solve : CircleFamily ι → Plane) : Prop :=
  ∀ F : CircleFamily ι, F.active.Nonempty →
    ∀ y, (F.labels y).card ≤ (F.labels (solve F)).card

/-- A bounded natural-valued score on a nonempty domain attains its maximum. -/
theorem exists_score_max {X : Type*} [Nonempty X] (score : X → ℕ) (n : ℕ)
    (bound : ∀ x, score x ≤ n) : ∃ x, ∀ y, score y ≤ score x := by
  have hb : BddAbove (Set.range score) := ⟨n, by rintro _ ⟨x, rfl⟩; exact bound x⟩
  obtain ⟨x, hx⟩ : sSup (Set.range score) ∈ Set.range score :=
    Nat.sSup_mem (Set.range_nonempty score) hb
  refine ⟨x, fun y => ?_⟩
  rw [hx]
  exact le_csSup hb (Set.mem_range_self y)

omit [Fintype ι] in
/-- The planar contract is inhabited: its bounded natural-valued score
attains a maximum. This existence argument is not a search algorithm. -/
theorem exists_exact_on_circles : ∃ solve : CircleFamily ι → Plane, ExactOnCircles solve := by
  classical
  have attains (F : CircleFamily ι) : ∃ x : Plane, ∀ y, (F.labels y).card ≤ (F.labels x).card := by
    exact exists_score_max _ F.active.card fun _ => Finset.card_le_card (Finset.filter_subset _ _)
  exact ⟨fun F => (attains F).choose, fun F _ => (attains F).choose_spec⟩

private noncomputable def disks (a : ι → Space) (b : ι → ℝ)
    (hoff : ∀ i, |b i| < ‖a i‖ → (a i) 2 ≠ b i) : CircleFamily ι := by
  classical
  refine ⟨Finset.univ.filter (fun i => |b i| < ‖a i‖), fun i => circleCenter (a i) (b i),
    fun i => radiusSq (a i) (b i), fun i => decide ((a i) 2 < b i), ?_⟩
  intro i hi
  have hr := (Finset.mem_filter.mp hi).2
  exact radiusSq_pos _ _ hr (hoff i hr)

private theorem disks_labels (a : ι → Space) (b : ι → ℝ) (hoff) (x : Plane) :
    (disks a b hoff).labels x = planarLabels a b x := by
  classical
  ext i
  simp only [disks, CircleFamily.labels, planarLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : (a i) 2 < b i <;> simp [side, h]

private noncomputable def planarPoint (solve : CircleFamily ι → Plane)
    (a : ι → Space) (b : ι → ℝ)
    (hoff : ∀ i, |b i| < ‖a i‖ → (a i) 2 ≠ b i) : Plane := by
  classical
  let F := disks a b hoff
  exact if F.active.Nonempty then solve F else 0

private theorem planarPoint_max {solve : CircleFamily ι → Plane} (hs : ExactOnCircles solve)
    (a : ι → Space) (b : ι → ℝ) (hoff) (hr : ∃ i, |b i| < ‖a i‖) (y : Plane) :
    (planarLabels a b y).card ≤ (planarLabels a b (planarPoint solve a b hoff)).card := by
  classical
  obtain ⟨i, hi⟩ := hr
  have hne : (disks a b hoff).active.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  simpa only [planarPoint, hne, ↓reduceIte, disks_labels] using hs (disks a b hoff) hne y

private theorem off_in_frame (a : ι → Space) (b : ι → ℝ) (i : ι)
    (h : |b i| < ‖(chosenFrame a b ∘ a) i‖) : ((chosenFrame a b ∘ a) i) 2 ≠ b i :=
  chosenFrame_off a b i (by simpa [Function.comp_def] using h)

/-- Change orthonormal coordinates, solve for a planar witness, rescore the
sphere candidates, and map the winner back to the original coordinates. -/
noncomputable def deepestCap (solve : CircleFamily ι → Plane) (a : ι → Space) (b : ι → ℝ) : Space :=
  let e := chosenFrame a b
  let A := e ∘ a
  e.symm (bestCandidate A b (planarPoint solve A b (off_in_frame a b)))

theorem deepestCap_spec {solve : CircleFamily ι → Plane} (hs : ExactOnCircles solve)
    (a : ι → Space) (b : ι → ℝ) :
    ‖deepestCap solve a b‖ = 1 ∧ ∀ u, ‖u‖ = 1 →
      (capLabels a b u).card ≤ (capLabels a b (deepestCap solve a b)).card := by
  let e := chosenFrame a b
  let A := e ∘ a
  let x := planarPoint solve A b (off_in_frame a b)
  have h := best_in_frame a b e (chosenFrame_off a b) x
    (fun hr => planarPoint_max hs A b (off_in_frame a b) hr)
  exact ⟨h.1, h.2.1⟩

private noncomputable def anchorVector (solve : CircleFamily ι → Plane)
    (p : ι → Space) (i : ι) : Space :=
  deepestCap solve (fun j => p j - p i) (fun j => ‖p j - p i‖ ^ 2 / 2)

private theorem anchorBest (p U : ι → Space) (hne : Nonempty ι) :
    ∃ i, ∀ j, anchorCapDepth p j (U j) ≤ anchorCapDepth p i (U i) := by
  classical
  have := hne
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun i => anchorCapDepth p i (U i))
    Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

/-- Choose a best anchor. For the empty input the specified centre is the origin. -/
noncomputable def ballCenter (solve : CircleFamily ι → Plane) (p : ι → Space) : Space := by
  classical
  let U := anchorVector solve p
  exact if h : Nonempty ι then
    let i := (anchorBest p U h).choose
    p i + U i
  else 0

structure BallResult (ι : Type*) where
  center : Space
  count : ℕ
  indices : Finset ι

noncomputable def place (solve : CircleFamily ι → Plane) (p : ι → Space) : BallResult ι := by
  classical
  let c := ballCenter solve p
  let I := Finset.univ.filter fun j => dist c (p j) ≤ 1
  exact ⟨c, I.card, I⟩

/-- The only solver hypothesis concerns planar circles. The output is in
the original coordinates and index type, including for repeated sites. -/
theorem place_spec {solve : CircleFamily ι → Plane} (hs : ExactOnCircles solve) (p : ι → Space) :
    let r := place solve p
    r.count = r.indices.card ∧ (∀ j, j ∈ r.indices ↔ dist r.center (p j) ≤ 1) ∧
      ∀ y : Space, (Finset.univ.filter fun j => dist y (p j) ≤ 1).card ≤ r.count := by
  classical
  refine ⟨rfl, fun j => by simp [place], fun y => ?_⟩
  change closedBallDepth p 1 y ≤ closedBallDepth p 1 (ballCenter solve p)
  by_cases h : Nonempty ι
  · let U := anchorVector solve p
    have caps (i : ι) := deepestCap_spec hs (fun j => p j - p i) (fun j => ‖p j - p i‖ ^ 2 / 2)
    let i := (anchorBest p U h).choose
    have hopt := optimal_of_anchor_cap_maxima p zero_le_one U (fun j => (caps j).1)
      (fun j => (caps j).2) i (anchorBest p U h).choose_spec
    simpa [ballCenter, h, i, U] using hopt.1 y
  · have : IsEmpty ι := not_nonempty_iff.mp h
    simp [closedBallDepth]

end Lumii.SpatialCoverage
