import Lumii.PlaneCut.Box
import Lumii.PlaneCut.Budget
import Lumii.PlaneCut.Local

/-!
Generate the cutting one node at a time. Two local inputs are still
required: a trace approximation on the parent and a stopped-wall drawing
of the selected circles. Neither input supplies a winner, a conflict
bound, a level count or a tree. The choice of sample, carry rule, stop
level, propagation of records and search are defined here or in `visit`.
-/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut
noncomputable section

variable {ι : Type*}

structure Builder (ι : Type*) where
  ρ : ℕ
  j : ℕ
  capacity : ℕ
  factor : ℕ
  cell : ι → Set Plane
  probe : ι → Plane
  square : ℝ → ι
  compress : ι → Finset Key → Sketch
  features : Finset Key → ι → List Feature
  pieces : Finset Key → ι → List ι

def Builder.draw (B : Builder ι) (H : Finset Key) : Plan ι :=
  ⟨B.cell, B.probe, B.features H, B.pieces H⟩

def Builder.t (B : Builder ι) : ℕ := 4 * B.ρ * B.j

def Positive (F : Finset Key) := ∀ k ∈ F, 0 < k.2

/-- Local geometry obligations only. An empty sample carries the parent.
Every sampled rim in the parent lies on the new boundary. -/
structure Draws (B : Builder ι) : Prop where
  root : ∀ r, 0 < r → B.cell (B.square r) = box (-r) r r
  carry : ∀ a, B.features ∅ a = [] ∧ B.pieces ∅ a = [a]
  split : ∀ a H, Positive H → H.card ≤ B.t → conflicts H (B.cell a) = H →
    Split (B.draw H) a
  onCut : ∀ a H, Positive H → H.card ≤ B.t → conflicts H (B.cell a) = H →
    ∀ k ∈ H, ∀ x ∈ B.cell a, ‖x - k.1‖^2 = k.2 →
      ∃ f ∈ B.features H a, x ∈ f.region
  count : ∀ a H, Positive H → H.card ≤ B.t → conflicts H (B.cell a) = H →
    ((B.pieces H a).length : ℝ) ≤
      32 * (1 + (H.card : ℝ) + unorderedPairCount H (B.cell a))
  total : ∀ a H, Positive H → H.card ≤ B.t → conflicts H (B.cell a) = H →
    ((B.features H a).length : ℝ) + (B.pieces H a).length ≤
      B.factor * (1 + (H.card : ℝ) + unorderedPairCount H (B.cell a))

structure Builds (B : Builder ι) : Prop extends Draws B where
  ratio : 2 ≤ B.ρ
  power : 0 < B.j
  coefficient : 32 * (1 + (B.t : ℝ) + (B.t : ℝ)^2 / (4 * (B.ρ : ℝ))) ≤ (B.ρ : ℝ)^2/2
  summary : ∀ a F, Positive F → F.Nonempty → conflicts F (B.cell a) = F →
    (B.compress a F).pool.card ≤ B.capacity ∧
    ∃ μ, Approximates (B.compress a F) F (B.cell a) (fun U => U ∈ Set.range B.cell) B.ρ B.j μ

structure Cursor (ι : Type*) where
  id : ι
  active : Finset Key
  bound : ℝ

namespace Builder

def start (B : Builder ι) (S : Finset Key) : Cursor ι :=
  ⟨B.square (boxRadius S), S, S.card⟩

def sample (B : Builder ι) (a : Cursor ι) : Finset Key :=
  if (a.active.card : ℝ) ≤ a.bound / B.ρ then ∅
  else (B.compress a.id a.active).choose (B.cell a.id) B.ρ B.j

def descend (B : Builder ι) (a : Cursor ι) (u : ι) : Cursor ι :=
  ⟨u, conflicts a.active (B.cell u), a.bound / B.ρ⟩

def plan (B : Builder ι) : Plan (Cursor ι) where
  cell a := B.cell a.id
  probe a := B.probe a.id
  cuts a := B.features (B.sample a) a.id
  children a := (B.pieces (B.sample a) a.id).map (B.descend a)

def solve (B : Builder ι) (S : Finset Key) (inside outside : Weight) : Answer :=
  if S = ∅ then (0, 0) else
    planeDepth B.plan (Nat.log B.ρ S.card) (B.start S) (point (boxRadius S) (boxRadius S))
      S inside outside

variable {B : Builder ι} {S : Finset Key} {a : Cursor ι} {l : ℕ}

structure Record (B : Builder ι) (S : Finset Key) (l : ℕ) (a : Cursor ι) : Prop where
  active : a.active = conflicts S (B.cell a.id)
  bound : a.bound = (S.card : ℝ) / (B.ρ : ℝ)^l

theorem start_record (hb : Draws B) (hp : Positive S) : Record B S 0 (B.start S) := by
  constructor
  · simp only [start, hb.root _ (boxRadius_pos S)]
    exact (root_conflicts _ hp (box_encloses S)).symm
  · simp [start]

private theorem lift_split (hs : Split (B.draw (B.sample a)) a.id) :
    Split B.plan a := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    change x ∈ (B.draw (B.sample a)).cell a.id ↔ _
    rw [hs.cover]
    simp only [plan, draw, List.mem_map, descend]
    constructor
    · rintro (h | ⟨c, hc, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, ⟨c, hc, rfl⟩, hx⟩
    · rintro (h | ⟨_, ⟨c, hc, rfl⟩, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨c, hc, hx⟩
  · simpa only [Plan.parts, plan, draw, List.map_map, Function.comp_def, descend] using hs.separate
  · intro c hc
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
    exact hs.child u hu

private theorem record_next (ha : Record B S l a) (sp : Split B.plan a)
    {c : Cursor ι} (hc : c ∈ B.plan.children a) : Record B S (l+1) c := by
  have sub := sp.sub hc
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
  constructor
  · change conflicts a.active (B.cell u) = _
    rw [ha.active]
    exact conflicts_nested sub
  · simp only [descend, ha.bound, pow_succ, div_div]

private theorem no_meeting (hb : Draws B) {H : Finset Key} {i u : ι}
    (hp : Positive H) (hn : H.card ≤ B.t) (hf : conflicts H (B.cell i) = H)
    (hu : u ∈ B.pieces H i) (F : Finset Key) :
    Disjoint (conflicts F (B.cell u)) H := by
  classical
  have sp := hb.split i H hp hn hf
  apply Finset.disjoint_left.mpr
  intro k hk hkh
  obtain ⟨_, x, hx, hr⟩ := Finset.mem_filter.mp hk
  obtain ⟨f, hfm, hfx⟩ := hb.onCut i H hp hn hf k hkh x (sp.sub hu hx) hr
  have cross := (List.pairwise_append.mp sp.separate).2.2
  exact Set.disjoint_left.mp (cross _ (List.mem_map_of_mem hfm)
    _ (List.mem_map_of_mem hu)) hfx hx

/-- Count all features separately from the child recurrence. Merely
bounding the number of children would allow arbitrarily subdivided walls. -/
private theorem bounded_drawing (hb : Draws B) {i : ι} {H : Finset Key}
    (hp : Positive H) (hn : H.card ≤ B.t) (hf : conflicts H (B.cell i) = H) :
    ((B.features H i).length : ℝ) + (B.pieces H i).length ≤
      B.factor * (1 + (B.t : ℝ) + (B.t : ℝ)^2) := by
  have hcard : (pairs H (B.cell i)).card ≤ H.card ^ 2 := by
    classical
    unfold pairs
    exact (Finset.card_filter_le _ _).trans_eq (by simp [pow_two])
  have hP : unorderedPairCount H (B.cell i) ≤ (B.t : ℝ)^2 := by
    have h : ((pairs H (B.cell i)).card : ℝ) ≤ (B.t : ℝ)^2 := by
      exact_mod_cast hcard.trans (Nat.pow_le_pow_left hn 2)
    unfold unorderedPairCount
    linarith [sq_nonneg (B.t : ℝ)]
  exact (hb.total i H hp hn hf).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_right (Nat.cast_le.mpr hn) _) hP) (by positivity))

/-- Discharge the local split estimates by applying the selector to this
parent's compressed pool. The split decision uses only the list size. -/
theorem step (hb : Builds B) (hp : Positive S) (ha : Record B S l a) :
    Split B.plan a ∧ LocalBudget B.plan S B.ρ B.t ((S.card : ℝ) / (B.ρ : ℝ)^(l+1)) a ∧
      ((B.plan.cuts a).length : ℝ) + (B.plan.children a).length ≤
        B.factor * (1 + (B.t : ℝ) + (B.t : ℝ)^2) := by
  classical
  have hbnd : (S.card : ℝ) / (B.ρ : ℝ)^(l+1) = a.bound / B.ρ := by
    rw [ha.bound, pow_succ, div_div]
  have load : B.plan.load S a = a.active.card := congrArg Finset.card ha.active.symm
  rw [hbnd]
  rcases le_or_gt (a.active.card : ℝ) (a.bound / B.ρ) with small | large
  · have he : B.sample a = ∅ := by rw [sample, ite_eq_left small]
    have sp : Split (B.draw (B.sample a)) a.id := by
      rw [he]
      exact hb.split _ ∅ (by simp [Positive]) (by simp) (by simp [conflicts])
    refine ⟨lift_split sp, ⟨fun _ => ?_, ?_, ?_⟩, ?_⟩
    · simp [plan, he, (hb.carry a.id).2]
    · rw [load]
      exact fun h => (small.not_gt h).elim
    · rw [load]
      exact fun h => (small.not_gt h).elim
    · simp only [plan, he, List.length_map]
      exact bounded_drawing hb.toDraws (H := ∅) (i := a.id)
        (by simp [Positive]) (by simp) (by simp [conflicts])
  · have hf : 0 < (a.active.card : ℝ) :=
      lt_of_le_of_lt (by rw [ha.bound]; positivity) large
    have pos : Positive a.active := fun k hk =>
      hp k (conflicts_subset (ha.active ▸ hk : k ∈ conflicts S (B.cell a.id)))
    have own : conflicts a.active (B.cell a.id) = a.active := by
      rw [ha.active, conflicts_nested (Set.Subset.refl _)]
    obtain ⟨_, μ, hm⟩ := hb.summary a.id a.active pos
      (Finset.card_pos.mp (Nat.cast_pos.mp hf)) own
    have he : B.sample a = (B.compress a.id a.active).choose (B.cell a.id) B.ρ B.j := by
      rw [sample, ite_eq_right large.not_ge]
    have ch := Sketch.choose_spec hm hb.ratio hb.power
    rw [← he] at ch
    obtain ⟨sub, hn, pairs, shrink⟩ := ch
    have pp : Positive (B.sample a) := fun k hk => pos k (sub hk)
    have hs : conflicts (B.sample a) (B.cell a.id) = B.sample a := by
      refine Finset.Subset.antisymm conflicts_subset ?_
      intro k hk
      have h := sub hk
      rw [← own] at h
      exact Finset.mem_filter.mpr ⟨hk, (Finset.mem_filter.mp h).2⟩
    have sp := hb.split a.id _ pp hn hs
    refine ⟨lift_split sp, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [load]
      exact fun h => (large.not_ge h).elim
    · intro _ c hc
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
      rw [load]
      have hu' : B.cell u ⊆ B.cell a.id := sp.sub hu
      have h := shrink (B.cell u) ⟨u, rfl⟩ hu' (no_meeting hb.toDraws pp hn hs hu a.active)
      rw [ha.active, conflicts_nested hu', ← ha.active] at h
      exact h
    · intro _
      rw [load]
      change (((B.pieces (B.sample a) a.id).map (B.descend a)).length : ℝ) ≤ _
      rw [List.length_map]
      refine (hb.count a.id _ pp hn hs).trans ?_
      change _ ≤ 32 * (1 + (B.t : ℝ) + 4 * (B.t : ℝ)^2 *
        (4 * unorderedPairCount (conflicts S (B.cell a.id)) (B.cell a.id) /
          (a.active.card : ℝ)^2 + 1 / (16 * (B.ρ : ℝ))))
      rw [← ha.active]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add_right (Nat.cast_le.mpr hn) _) pairs) (by norm_num)
    · simp only [plan, List.length_map]
      exact bounded_drawing hb.toDraws pp hn hs

theorem ready (hb : Builds B) (hp : Positive S) (ha : Record B S l a) (n : ℕ) :
    Ready B.plan n a := by
  induction n generalizing l a with
  | zero => trivial
  | succ n ih =>
    have sp := (step hb hp ha).1
    exact ⟨sp, fun _ hc => ih (record_next ha sp hc)⟩

theorem level_record (hb : Builds B) (hp : Positive S)
    (ha : a ∈ B.plan.level (B.start S) l) : Record B S l a := by
  induction l generalizing a with
  | zero =>
    simp only [Plan.level, List.mem_singleton] at ha
    subst a
    exact start_record hb.toDraws hp
  | succ l ih =>
    obtain ⟨p, hp', hc⟩ := List.mem_flatMap.mp ha
    exact record_next (ih hp') (step hb hp (ih hp')).1 hc

theorem schedule (hb : Builds B) (hp : Positive S) (hn : S.Nonempty) :
    Schedule B.plan S (B.start S) (Nat.log B.ρ S.card) B.ρ B.t := by
  refine ⟨ready hb hp (start_record hb.toDraws hp) _, hn.card_pos, ?_,
    Nat.cast_nonneg _, hb.coefficient, ?_, ?_, fun l _ _ ha =>
      (step hb hp (level_record hb hp ha)).2.1⟩
  · exact_mod_cast hb.ratio
  · exact_mod_cast Nat.pow_log_le_self B.ρ hn.card_pos.ne'
  · exact_mod_cast Nat.lt_pow_succ_log_self (show 1 < B.ρ from hb.ratio) S.card

/-- The empty family returns the origin without constructing a cutting. -/
theorem solve_spec (hb : Builds B) (hp : Positive S) (inside outside : Weight)
    (hn : ∀ k ∈ S, 0 ≤ inside k ∧ 0 ≤ outside k) :
    let r := B.solve S inside outside
    r.2 = realScore S inside outside r.1 ∧ ∀ x, realScore S inside outside x ≤ r.2 := by
  unfold solve
  split
  · rename_i h
    simp [h, realScore]
  apply planeDepth_spec _ _ _ _ S inside outside hp hn (ready hb hp (start_record hb.toDraws hp) _)
  · simp [plan, start, hb.root _ (boxRadius_pos S), box, point]
  · simpa only [plan, start, hb.root _ (boxRadius_pos S)] using box_encloses S

end Builder
end
end Lumii.PlaneCut
