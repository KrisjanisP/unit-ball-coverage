import Lumii.PlaneCut.Run
import Lumii.PlaneCut.Batch
import Lumii.PlaneCut.Grouped

/-!
Charges for the generated traversal. The first bound counts the two
strict side scans, probe and score evaluations. It does not charge for
compression, drawing, candidate generation or sorting. The second bound
takes local work and frame estimates for *all* operations as hypotheses.
-/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut
noncomputable section

def Feature.checks (F : Finset Key) : Feature → ℕ
  | .vertex _ => F.card
  | .edge e => F.card + Sweep.evaluations (Sweep.sortedGroups F e.contacts)

theorem Feature.checks_le (F : Finset Key) (f : Feature) : f.checks F ≤ 9 * F.card := by
  cases f with
  | vertex => simp only [checks]; omega
  | edge e => exact Sweep.evaluation_bound e F

namespace Trapezoid

/-- Two filters, each testing two strict inequalities per candidate.
Allow one probe evaluation even for a retained key. -/
def childChecks (F : Finset Key) (c : Trapezoid) : ℕ :=
  ∑ k ∈ F, (4 * (c.tests k.1).card + 1)

theorem childChecks_le (F : Finset Key) (c : Trapezoid) : childChecks F c ≤ 45 * F.card := by
  calc
    _ ≤ ∑ _ ∈ F, 45 := Finset.sum_le_sum fun k _ => by have := c.test_count k.1; omega
    _ = _ := by simp [Nat.mul_comm]

def checks (B : Builder Trapezoid) (a : Cursor Trapezoid) : ℝ :=
  if a.bound < B.ρ then
    ((leafPoints a.active a.id.band.region).card : ℝ) * a.active.card
  else
    (((B.plan.cuts a).map (Feature.checks a.active)).sum : ℝ) +
    (((B.plan.children a).map (fun c => childChecks a.active c.id)).sum : ℝ)

def checkFactor (B : Builder Trapezoid) : ℝ :=
  (1 + (B.ρ : ℝ) + 2 * (B.ρ : ℝ)^2) + 45 * (B.factor : ℝ) * (1 + (B.t : ℝ) + (B.t : ℝ)^2)

variable {B : Builder Trapezoid} {S : Finset Key}

/-- On every visited cursor of a nonempty run the branch in `checks`
recognizes exactly the zero-remaining-depth branch of `run`. -/
theorem leaf_iff (hb : Builds B) (hp : Positive S) (hs : S.Nonempty)
    {j : ℕ} (hj : j ≤ Nat.log B.ρ S.card) {a : Cursor Trapezoid}
    (ha : a ∈ B.plan.level (B.start S) j) :
    a.bound < B.ρ ↔ j = Nat.log B.ρ S.card := by
  have sch := Builder.schedule hb hp hs
  have hr : 0 < (B.ρ : ℝ) := by linarith [sch.ratio]
  rw [(Builder.level_record hb hp ha).bound, div_lt_iff₀ (pow_pos hr _),
    mul_comm, ← pow_succ]
  constructor
  · intro hm
    by_contra hn
    exact hm.not_ge ((pow_le_pow_right₀ (by linarith [sch.ratio])
      (show j+1 ≤ Nat.log B.ρ S.card by omega)).trans sch.lower)
  · intro h
    subst j
    exact sch.upper

/-- In particular, the first non-leaf size cannot be handled by
silently carrying the root or using the slow global scan. -/
theorem root_splits (hb : Builds B) (hp : Positive S) (hm : B.ρ ≤ S.card) :
    1 ≤ Nat.log B.ρ S.card ∧ (B.sample (B.start S)).Nonempty := by
  have hs : S.Nonempty := Finset.card_pos.mp (by have := hb.ratio; omega)
  have sch := Builder.schedule hb hp hs
  have hl : 1 ≤ Nat.log B.ρ S.card :=
    (Nat.le_log_iff_pow_le (show 1 < B.ρ from hb.ratio) hs.card_pos.ne').mpr (by simpa)
  refine ⟨hl, Finset.nonempty_iff_ne_empty.mpr ?_⟩
  intro he
  let a := B.start S
  have ha : a ∈ B.plan.level a 0 := by simp [Plan.level]
  have hc : B.descend a a.id ∈ B.plan.level a 1 := by
    rw [Plan.level]
    apply List.mem_flatMap.mpr
    refine ⟨a, ha, ?_⟩
    change (B.descend a a.id) ∈ (B.pieces (B.sample a) a.id).map _
    rw [show B.sample a = ∅ from he, (hb.carry a.id).2]
    simp
  have bound := sch.level_load hl hc
  have load : B.plan.load S (B.descend a a.id) = S.card :=
    congrArg Finset.card (Builder.start_record hb.toDraws hp).active.symm
  rw [load, pow_one, le_div_iff₀ (by linarith [sch.ratio])] at bound
  have hm' : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  nlinarith [sch.ratio]

private theorem list_cap {α : Type*} (L : List α) (f : α → ℕ) (u : ℕ) (h : ∀ a, f a ≤ u) :
    ((L.map f).sum : ℝ) ≤ (L.length : ℝ) * u := by
  have hl := List.sum_le_sum (l := L) (f := f) (g := fun _ => u) (fun a _ => h a)
  have hl' : (L.map f).sum ≤ L.length * u := by simpa [List.map_const] using hl
  exact_mod_cast hl'

theorem local_checks (hb : Builds B) (hp : Positive S) (hs : S.Nonempty)
    {j : ℕ} (hj : j ≤ Nat.log B.ρ S.card) {a : Cursor Trapezoid}
    (ha : a ∈ B.plan.level (B.start S) j) :
    checks B a ≤ checkFactor B * ((B.plan.load S a : ℝ) + 1) := by
  classical
  have recd := Builder.level_record hb hp ha
  have load : B.plan.load S a = a.active.card := congrArg Finset.card recd.active.symm
  have hu : (a.active.card : ℝ) ≤ a.bound := by
    rw [← load, recd.bound]
    exact (Builder.schedule hb hp hs).level_load hj ha
  have hfac : 0 ≤ checkFactor B := by unfold checkFactor; positivity
  rw [load]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hfac)
  unfold checks
  split
  · rename_i h
    have hsmall := (hu.trans h.le)
    have hc : (leafPoints a.active a.id.band.region).card ≤
        1 + a.active.card + 2 * a.active.card^2 :=
      (Finset.card_filter_le _ _).trans (card_witnesses_le a.active)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold checkFactor
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hc' : ((leafPoints a.active a.id.band.region).card : ℝ) ≤
        1 + (a.active.card : ℝ) + 2 * (a.active.card : ℝ)^2 := by exact_mod_cast hc
    exact hc'.trans (by gcongr)
  · have total := (Builder.step hb hp recd).2.2
    have hf := list_cap (B.plan.cuts a) (Feature.checks a.active) (45*a.active.card)
      (fun f => (Feature.checks_le a.active f).trans (by omega))
    have hc := list_cap (B.plan.children a) (fun c => childChecks a.active c.id) (45*a.active.card)
      (fun _ => childChecks_le _ _)
    refine (add_le_add hf hc).trans ?_
    rw [← add_mul, Nat.cast_mul, Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_right total (by positivity)).trans ?_
    unfold checkFactor
    rw [add_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact le_of_eq (by ring)

def workFactor (B : Builder Trapezoid) (C : ℝ) (β : ℕ) : ℝ :=
  (2 * (512 * (B.t : ℝ)^2) + 1) *
    (C * (2 * (1 + 2 * Real.log (B.ρ : ℝ))^β)) * B.ρ * Cost.workSeries B.ρ β

/-- This count needs no time or space hypothesis on any local routine. -/
theorem checks_quadratic (hb : Builds B) (hp : Positive S) (hs : S.Nonempty) :
    B.plan.dfsWork (checks B) (Nat.log B.ρ S.card) (B.start S) ≤
      workFactor B (checkFactor B) 0 * (S.card : ℝ)^2 := by
  apply (Builder.schedule hb hp hs).quadratic (checks B) (checkFactor B) 0
    (by unfold checkFactor; positivity)
  intro j hj a ha
  simpa only [pow_zero, mul_one] using local_checks hb hp hs hj ha

/-- Count one record plus all active keys at each live call, without
assuming a cost for selection or a representation of working memory. -/
theorem active_linear (hb : Builds B) (hp : Positive S) (hs : S.Nonempty) :
    B.plan.peak (fun a => 1 + (a.active.card : ℝ)) (Nat.log B.ρ S.card) (B.start S) ≤
      4 * (S.card : ℝ) := by
  have charge := (Builder.schedule hb hp hs).linear (fun a => 1 + (a.active.card : ℝ))
    1 zero_le_one (by
      intro j hj a ha
      have load : B.plan.load S a = a.active.card :=
        congrArg Finset.card (Builder.level_record hb hp ha).active.symm
      rw [load, one_mul])
  simpa only [mul_one] using charge

/-- If the work and retained words for each invocation have the stated
uniform bounds, the sum of work and peak of simultaneous frames satisfy
the quadratic and linear bounds for this generated search. -/
theorem resources (hb : Builds B) (hp : Positive S) (hs : S.Nonempty)
    (work frame : Cursor Trapezoid → ℝ) (C D : ℝ) (β : ℕ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (localBound : ∀ j ≤ Nat.log B.ρ S.card, ∀ a ∈ B.plan.level (B.start S) j,
      work a ≤ C * ((a.active.card : ℝ) + 1) * (1 + Real.log ((a.active.card : ℝ) + 1))^β ∧
      frame a ≤ D * (1 + (a.active.card : ℝ))) :
    B.plan.dfsWork work (Nat.log B.ρ S.card) (B.start S) ≤ workFactor B C β * (S.card : ℝ)^2 ∧
    B.plan.peak frame (Nat.log B.ρ S.card) (B.start S) ≤ 4 * D * S.card := by
  have sch := Builder.schedule hb hp hs
  refine ⟨sch.quadratic work C β hC ?_, sch.linear frame D hD ?_⟩
  · intro j hj a ha
    have load : B.plan.load S a = a.active.card :=
      congrArg Finset.card (Builder.level_record hb hp ha).active.symm
    rw [load]
    exact (localBound j hj a ha).1
  · intro j hj a ha
    have load : B.plan.load S a = a.active.card :=
      congrArg Finset.card (Builder.level_record hb hp ha).active.symm
    rw [load]
    exact (localBound j hj a ha).2

/-- The fast traversal on grouped keys, with the original indexed score. -/
theorem indexed_spec {α : Type*} (hb : Builds B) (hg : UsesBands B)
    (L : Finset α) (key : α → Key) (inside outside : α → ℝ)
    (hp : ∀ a ∈ L, 0 < (key a).2) (hn : ∀ a ∈ L, 0 ≤ inside a ∧ 0 ≤ outside a) :
    let r := solve B (L.image key) (groupedWeight L key inside) (groupedWeight L key outside)
    r.2 = inputScore L key inside outside r.1 ∧ ∀ x, inputScore L key inside outside x ≤ r.2 := by
  have hpos : Positive (L.image key) := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact hp a ha
  have hn' : ∀ k ∈ L.image key,
      0 ≤ groupedWeight L key inside k ∧ 0 ≤ groupedWeight L key outside k := by
    intro k _
    constructor
    · exact Finset.sum_nonneg fun a ha => (hn a (Finset.mem_filter.mp ha).1).1
    · exact Finset.sum_nonneg fun a ha => (hn a (Finset.mem_filter.mp ha).1).2
  simpa only [grouped_realScore_eq] using solve_spec hb hg hpos _ _ hn'

end Trapezoid
end
end Lumii.PlaneCut
