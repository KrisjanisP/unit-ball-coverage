import Lumii.PlaneCut.Reduce.Meter
import Lumii.PlaneCut.Sort.Plan

/-!
One bound for checks, sort comparisons and binomial summands. One peak
for retained keys, pending lists, merge-sort buffers and the specified
mask reserve. These counters do not include every operation or word.
-/

namespace Lumii.PlaneCut
noncomputable section
open scoped Classical

namespace Trapezoid
open Reduce

def binomials (C : Catalogue Key) (B : Builder Trapezoid) (a : Cursor Trapezoid) : ℕ :=
  if a.bound < B.ρ ∨ (a.active.card : ℝ) ≤ a.bound / B.ρ then 0
  else (C.meteredCompress B.ρ a.active).2

/-- The carry branch just changes the bound. Count a visit even on an
empty active list, but charge no synthetic child scan. -/
def visitChecks (B : Builder Trapezoid) (a : Cursor Trapezoid) : ℝ :=
  1 + if ¬ a.bound < B.ρ ∧ (a.active.card : ℝ) ≤ a.bound / B.ρ then 0 else checks B a

def counted (C : Catalogue Key) (B : Builder Trapezoid) (a : Cursor Trapezoid) : ℝ :=
  visitChecks B a + Sort.comparisons (Sort.jobs B a) + binomials C B a

def reserved (C : Catalogue Key) (B : Builder Trapezoid) (a : Cursor Trapezoid) : ℝ :=
  (1 + (a.active.card : ℝ)) + Sort.waiting B a + Sort.scratch (Sort.jobs B a) +
    (if a.bound < B.ρ ∨ (a.active.card : ℝ) ≤ a.bound / B.ρ then 0
     else C.reserve B.ρ 2 a.active)

def sortFactor (B : Builder Trapezoid) : ℝ := Sort.slotCap B * (2 * logs (Sort.slotCap B))
def countFactor (C : Catalogue Key) (B : Builder Trapezoid) : ℝ :=
  (1 + checkFactor B) + sortFactor B + 2 * C.factor B.ρ 2
def reserveFactor (C : Catalogue Key) (B : Builder Trapezoid) : ℝ :=
  1 + (Sort.outputCap B : ℝ) + 6 * Sort.slotCap B + C.liveFactor B.ρ 2

theorem sortFactor_nonneg (B : Builder Trapezoid) : 0 ≤ sortFactor B := by
  unfold sortFactor
  have := zero_le_one.trans (logs_one (Sort.slotCap B))
  positivity

theorem countFactor_nonneg (C : Catalogue Key) (B : Builder Trapezoid) :
    0 ≤ countFactor C B := by
  unfold countFactor checkFactor
  have := sortFactor_nonneg B
  have := C.factor_nonneg B.ρ 2
  positivity

theorem reserveFactor_nonneg (C : Catalogue Key) (B : Builder Trapezoid) :
    0 ≤ reserveFactor C B := by
  unfold reserveFactor
  have := C.live_nonneg B.ρ 2
  positivity

variable {B : Builder Trapezoid} {a : Cursor Trapezoid} {j : ℕ} {S : Finset Key}

private theorem binomials_le (C : Catalogue Key) (hb : Builds B) (hp : Positive S)
    (ha : a ∈ B.plan.level (B.start S) j) :
    (binomials C B a : ℝ) ≤ 2 * C.factor B.ρ 2 * ((a.active.card : ℝ)+1) *
      logs a.active.card ^ (4*(C.h+2)) := by
  have hr : 0 < B.ρ := lt_of_lt_of_le (by decide : 0 < 2) hb.ratio
  unfold binomials
  split
  · rw [Nat.cast_zero]
    have := C.factor_nonneg B.ρ 2
    have := zero_le_one.trans (logs_one a.active.card)
    positivity
  · rename_i h
    have recd := Builder.level_record hb hp ha
    have pos : (0 : ℝ) < a.active.card :=
      lt_of_le_of_lt (by rw [recd.bound]; positivity) (lt_of_not_ge (not_or.mp h).2)
    exact (C.meteredCompress_spec B.ρ a.active (Finset.card_pos.mp (Nat.cast_pos.mp pos))).2.trans
      (C.total_le B.ρ 2 hr _)

theorem local_counters (C : Catalogue Key) (hb : Builds B)
    (df : B.features = Wall.drawing.features) (dp : B.pieces = Wall.drawing.pieces)
    (hp : Positive S) (hs : S.Nonempty) (hj : j ≤ Nat.log B.ρ S.card)
    (ha : a ∈ B.plan.level (B.start S) j) :
    counted C B a ≤ countFactor C B * ((a.active.card : ℝ)+1) *
      logs a.active.card ^ (4*(C.h+2)) ∧
    reserved C B a ≤ reserveFactor C B * (1 + (a.active.card : ℝ)) := by
  have hslots := Sort.jobs_le hb df dp hp hs hj ha
  have hr : 0 < B.ρ := lt_of_lt_of_le (by decide : 0 < 2) hb.ratio
  constructor
  · have hc := local_checks hb hp hs hj ha
    have load : B.plan.load S a = a.active.card :=
      congrArg Finset.card (Builder.level_record hb hp ha).active.symm
    rw [load] at hc
    have hv : visitChecks B a ≤ (1 + checkFactor B) * ((a.active.card : ℝ)+1) := by
      have h : 0 ≤ checkFactor B * ((a.active.card : ℝ)+1) := by unfold checkFactor; positivity
      unfold visitChecks
      split <;> linarith [Nat.cast_nonneg (α := ℝ) a.active.card]
    have ht : (Sort.comparisons (Sort.jobs B a) : ℝ) ≤
        sortFactor B * ((a.active.card : ℝ)+1) * logs a.active.card :=
      Sort.local_bound _ _ _ hslots
    have ho := logs_one a.active.card
    have hlog : logs a.active.card ≤ logs a.active.card ^ (4*(C.h+2)) :=
      le_self_pow₀ ho (by omega)
    have hsrt := sortFactor_nonneg B
    unfold counted countFactor
    rw [add_mul, add_mul (1 + checkFactor B), add_mul, add_mul ((1 + checkFactor B) * _)]
    refine add_le_add (add_le_add (hv.trans ?_) (ht.trans ?_)) (binomials_le C hb hp ha)
    · have hcheck : 0 ≤ (1 + checkFactor B) * ((a.active.card : ℝ)+1) := by
        unfold checkFactor
        positivity
      exact le_mul_of_one_le_right hcheck (ho.trans hlog)
    · exact mul_le_mul_of_nonneg_left hlog (by positivity)
  · have hw : (Sort.waiting B a : ℝ) ≤ Sort.outputCap B * ((a.active.card : ℝ)+1) := by
      exact_mod_cast Sort.waiting_le hb hp ha
    have hsc : (Sort.scratch (Sort.jobs B a) : ℝ) ≤
        6 * (Sort.slotCap B * ((a.active.card : ℝ)+1)) := by
      exact_mod_cast (Sort.scratch_le _).trans (Nat.mul_le_mul_left 6 hslots)
    have hm := C.reserve_le B.ρ 2 hr a.active
    have hl := C.live_nonneg B.ρ 2
    unfold reserved reserveFactor
    split <;> linarith [mul_nonneg hl (Nat.cast_nonneg (α := ℝ) a.active.card)]

end Trapezoid

namespace Stopped
open Trapezoid Trace

/-- Simultaneous bounds on the concrete counters for the stopped search. -/
theorem counters {S : Finset Key} (hp : Positive S) (hs : S.Nonempty) :
    let n := Nat.log builder.ρ S.card
    builder.plan.dfsWork (counted catalogue builder) n (builder.start S) ≤
      workFactor builder (countFactor catalogue builder) (4*(catalogue.h+2)) * (S.card : ℝ)^2 ∧
    builder.plan.peak (reserved catalogue builder) n (builder.start S) ≤
      4 * reserveFactor catalogue builder * S.card :=
  resources builds hp hs _ _ _ _ _ (countFactor_nonneg _ _) (reserveFactor_nonneg _ _)
    (fun _ hj _ ha => local_counters catalogue builds rfl rfl hp hs hj ha)

end Stopped
end
end Lumii.PlaneCut
