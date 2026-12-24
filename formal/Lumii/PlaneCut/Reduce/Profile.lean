import Lumii.PlaneCut.Reduce.MachineCost
import Lumii.PlaneCut.Trace.Engine
import Lumii.PlaneCut.Account
import Lumii.PlaneCut.Tally

/-!
Use the finite table program for compression. The local profile replaces
the binomial-summand count and the hypothetical request reserve by the
compression program's own work and reserve recurrences.
-/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut.Reduce.Machine
noncomputable section
open scoped Classical
open Trapezoid

variable {C : Catalogue Key} (M : Machine C)

def sketch (ρ : ℕ) (F : Finset Key) : Sketch :=
  let t := M.run ρ F
  ⟨t.kept.toFinset,weight t.kept,(Table.supports t.rows).toFinset⟩

theorem sketch_eq (p : Parameters C) (F : Finset Key) : M.sketch p.ρ F = p.sketch F := by
  have h : (M.run p.ρ F).kept = C.compress p.ρ F ∧
      (Table.supports (M.run p.ρ F).rows).toFinset = C.masks (C.compress p.ρ F) := by
    rcases F.eq_empty_or_nonempty with h | h
    · subst F
      simpa [run,runPadded,Catalogue.compress,merge,shorten,Halver.merge,Halver.trim,Table.supports]
        using M.masks (pad ∅)
    · have r := M.run_spec p.ρ F h
      refine ⟨r.1,?_⟩
      rw [← r.2.1,Table.supports]
      congr 2
      funext x
      congr 2
      exact Subsingleton.elim _ _
  simp only [sketch,Parameters.sketch,h.1,h.2]

def builder (p : Parameters C) : Builder Trapezoid :=
  {p.assemble Wall.drawing with compress := fun _ => M.sketch p.ρ}

theorem builder_eq (p : Parameters C) : M.builder p = p.assemble Wall.drawing := by
  rw [builder,funext (M.sketch_eq p)]
  rfl

def use (B : Builder Trapezoid) (a : Cursor Trapezoid) : ℕ × ℕ :=
  if a.bound < B.ρ ∨ (a.active.card : ℝ) ≤ a.bound / B.ρ then (0,0) else
    let t := M.run B.ρ a.active
    (t.spent,t.space)

def work (B : Builder Trapezoid) (a : Cursor Trapezoid) : ℝ :=
  visitChecks B a + Sort.comparisons (Sort.jobs B a) + (M.use B a).1

def frame (B : Builder Trapezoid) (a : Cursor Trapezoid) : ℝ :=
  (1 + (a.active.card : ℝ)) + Sort.waiting B a + Sort.scratch (Sort.jobs B a) + (M.use B a).2

def scaleWork (B : Builder Trapezoid) := countFactor C B + M.timeFactor B.ρ
def scaleFrame (B : Builder Trapezoid) := reserveFactor C B + M.spaceFactor B.ρ
def exponent := max (4*(C.h+2)) M.power

variable {B : Builder Trapezoid} {a : Cursor Trapezoid} {j : ℕ} {S : Finset Key}

theorem use_le (hb : Builds B) (hp : Positive S)
    (ha : a ∈ B.plan.level (B.start S) j) :
    ((M.use B a).1 : ℝ) ≤ M.timeFactor B.ρ * ((a.active.card : ℝ)+1) *
      logs a.active.card ^ M.power ∧
    ((M.use B a).2 : ℝ) ≤ M.spaceFactor B.ρ * (1+(a.active.card : ℝ)) := by
  have hr : 0 < B.ρ := lt_of_lt_of_le (by decide : 0 < 2) hb.ratio
  unfold use
  split
  · have := M.time_nonneg B.ρ
    have := M.space_nonneg B.ρ
    have := zero_le_one.trans (logs_one a.active.card)
    simp only [Nat.cast_zero]
    constructor <;> positivity
  · rename_i h
    have recd := Builder.level_record hb hp ha
    have pos : (0 : ℝ) < a.active.card :=
      lt_of_le_of_lt (by rw [recd.bound]; positivity) (lt_of_not_ge (not_or.mp h).2)
    exact M.charges B.ρ hr a.active (Finset.card_pos.mp (Nat.cast_pos.mp pos))

theorem local_profile (hb : Builds B)
    (df : B.features = Wall.drawing.features) (dp : B.pieces = Wall.drawing.pieces)
    (hp : Positive S) (hs : S.Nonempty) (hj : j ≤ Nat.log B.ρ S.card)
    (ha : a ∈ B.plan.level (B.start S) j) :
    M.work B a ≤ M.scaleWork B * ((a.active.card : ℝ)+1) * logs a.active.card ^ M.exponent ∧
    M.frame B a ≤ M.scaleFrame B * (1+(a.active.card : ℝ)) := by
  obtain ⟨t,s⟩ := M.use_le hb hp ha
  obtain ⟨u,v⟩ := local_counters C hb df dp hp hs hj ha
  have hc := countFactor_nonneg C B
  have ht := M.time_nonneg B.ρ
  have h := logs_one a.active.card
  constructor
  · have h₁ := u.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h
      (show 4*(C.h+2) ≤ M.exponent from le_max_left _ _)) (by positivity))
    have h₂ := t.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h
      (show M.power ≤ M.exponent from le_max_right _ _)) (by positivity))
    unfold work scaleWork
    rw [add_mul,add_mul]
    exact add_le_add ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans h₁) h₂
  · have h₁ : 0 ≤ C.reserve B.ρ 2 a.active := by
      unfold Catalogue.reserve
      split
      · exact add_nonneg (by positivity) (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
      · exact le_rfl
    unfold frame scaleFrame
    rw [add_mul]
    refine add_le_add (le_trans ?_ v) s
    unfold reserved
    exact le_add_of_nonneg_right (by split <;> simp [h₁])

theorem profile (hb : Builds B)
    (df : B.features = Wall.drawing.features) (dp : B.pieces = Wall.drawing.pieces)
    (hp : Positive S) (hs : S.Nonempty) :
    let n := Nat.log B.ρ S.card
    B.plan.dfsWork (M.work B) n (B.start S) ≤
      workFactor B (M.scaleWork B) M.exponent * (S.card : ℝ)^2 ∧
    B.plan.peak (M.frame B) n (B.start S) ≤ 4 * M.scaleFrame B * S.card :=
  resources hb hp hs _ _ _ _ _
    (add_nonneg (countFactor_nonneg C B) (M.time_nonneg B.ρ))
    (add_nonneg (reserveFactor_nonneg C B) (M.space_nonneg B.ρ))
    (fun _ hj _ ha => M.local_profile hb df dp hp hs hj ha)

end
end Lumii.PlaneCut.Reduce.Machine
