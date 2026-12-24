import Lumii.PlaneCut.Weighted.Stage
import Lumii.PlaneCut.Weighted.Leaf

/-!
Work and frame bounds on the mathematical plan for a traversal carrying weighted
records. Only true splits incur the compression charges. The fixed
allowance absorbs the leaf case, selector and drawing scans.
-/

namespace Lumii.PlaneCut.Program
noncomputable section
open scoped Classical
open Reduce Input Trapezoid

variable (P : Program)

def fixed := 1 + Block.leafBill P.base.ρ + P.other

def work (a : Cursor Trapezoid) : ℝ :=
  let k := a.active.card
  (((P.machine.use P.base a).1 + (P.fixed + P.slope*(k+1)*(Nat.clog 2 k+1)) : ℕ) : ℝ)

def frame (a : Cursor Trapezoid) : ℝ :=
  (((P.machine.use P.base a).2 + (P.fixed + P.slope*(a.active.card+1)) : ℕ) : ℝ)

def timeScale : ℝ := P.machine.timeFactor P.base.ρ + 2*((P.fixed : ℝ) + P.slope)
def spaceScale : ℝ := P.machine.spaceFactor P.base.ρ + ((P.fixed : ℝ) + P.slope)

theorem timeScale_nonneg : 0 ≤ P.timeScale := by
  unfold timeScale
  have := P.machine.time_nonneg P.base.ρ
  positivity

theorem spaceScale_nonneg : 0 ≤ P.spaceScale := by
  unfold spaceScale
  have := P.machine.space_nonneg P.base.ρ
  positivity

private theorem overhead (a d k β : ℕ) (hb : 1 ≤ β) :
    ((a+d*(k+1)*(Nat.clog 2 k+1) : ℕ) : ℝ) ≤
      2*((a : ℝ)+d)*((k : ℝ)+1)*logs k^β ∧
    ((a+d*(k+1) : ℕ) : ℝ) ≤ ((a : ℝ)+d)*(1+(k : ℝ)) := by
  have hl := logs_one k
  have h : (Nat.clog 2 k : ℝ)+1 ≤ 2*logs k^β := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by omega : β ≠ 0))
      (by norm_num : (0:ℝ) ≤ 2))
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Nat.clog_zero_right,Nat.cast_zero]; linarith
    exact height_le k hk
  push_cast
  have h0 : (a : ℝ) ≤ a*((k : ℝ)+1) := le_mul_of_one_le_right (by positivity) (by simp)
  have h1 : (a : ℝ)+d*((k : ℝ)+1) ≤ ((a : ℝ)+d)*((k : ℝ)+1) := by linarith
  refine ⟨?_,by linarith⟩
  have h2 := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) a)
    (show (1 : ℝ) ≤ (Nat.clog 2 k : ℝ)+1 by simp)
  refine le_trans ?_ ((mul_le_mul h1 h (by positivity) (by positivity)).trans_eq ?_)
  · linarith
  · ring

theorem local_bound {S : Finset Key} (hp : Positive S)
    {j : ℕ} {a : Cursor Trapezoid} (ha : a ∈ P.base.plan.level (P.base.start S) j) :
    P.work a ≤ P.timeScale * ((a.active.card : ℝ)+1) * logs a.active.card ^ P.machine.power ∧
      P.frame a ≤ P.spaceScale * (1+(a.active.card : ℝ)) := by
  obtain ⟨hw,hs⟩ := P.machine.use_le P.builds hp ha
  obtain ⟨ht,hf⟩ := overhead P.fixed P.slope a.active.card P.machine.power
    (by unfold Machine.power; omega)
  unfold work frame timeScale spaceScale
  dsimp only
  rw [Nat.cast_add,Nat.cast_add (P.machine.use P.base a).2,add_mul,add_mul,
    add_mul (P.machine.spaceFactor _)]
  exact ⟨add_le_add hw ht,add_le_add hs hf⟩

theorem ledger {S : Finset Key} (hp : Positive S) (hs : S.Nonempty) :
    let n := Nat.log P.base.ρ S.card
    P.base.plan.dfsWork P.work n (P.base.start S) ≤
      workFactor P.base P.timeScale P.machine.power * (S.card : ℝ)^2 ∧
    P.base.plan.peak P.frame n (P.base.start S) ≤ 4 * P.spaceScale * S.card :=
  resources P.builds hp hs _ _ _ _ _ P.timeScale_nonneg P.spaceScale_nonneg
    (fun _ _ _ ha => P.local_bound hp ha)

theorem base_allowance (a : Cursor Trapezoid) :
    (1 + Block.leafBill P.base.ρ + a.active.card : ℕ) ≤ P.work a ∧
    (1 + Block.leafBill P.base.ρ + a.active.card : ℕ) ≤ P.frame a := by
  have hs : 0 < P.slope := by unfold slope; positivity
  have h := Nat.le_mul_of_pos_left (a.active.card+1) hs
  have t := h.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos (Nat.clog 2 a.active.card)))
  rw [Nat.succ_eq_add_one] at t
  simp only [work,frame,fixed,Nat.cast_le]
  omega

theorem split_allowance {a : Cursor Trapezoid}
    (h : ¬ a.bound < P.base.ρ) (hl : ¬ (a.active.card : ℝ) ≤ a.bound/P.base.ρ)
    {t s : ℕ}
    (ht : t ≤ (P.machine.run P.base.ρ a.active).spent +
      (P.other + P.slope*(a.active.card+1)*(Nat.clog 2 a.active.card+1)))
    (hs : s ≤ (P.machine.run P.base.ρ a.active).space + (P.other + P.slope*(a.active.card+1))) :
    (t : ℝ) ≤ P.work a ∧ (s : ℝ) ≤ P.frame a := by
  have ho : P.other ≤ P.fixed := Nat.le_add_left _ _
  simp only [work,frame,Machine.use,h,hl,or_self,↓reduceIte,Nat.cast_le]
  exact ⟨ht.trans (Nat.add_le_add_left (Nat.add_le_add_right ho _) _),
    hs.trans (Nat.add_le_add_left (Nat.add_le_add_right ho _) _)⟩

end
end Lumii.PlaneCut.Program
