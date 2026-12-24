import Lumii.Driver.Recursive

/-!
Each label supplies one section. An ineligible row selects an extra equator.
Every section still scores all original labels. The scans accept any
attaining optimizer from each recursive call.
-/

open Lumii.Reduction
open scoped Classical

namespace Lumii.Driver
noncomputable section

variable {d n : ℕ}

def sectionNormal (a : Vec (d+1)) (b : ℝ) := if eligible a b then a else axis

def sectionLevel (a : Vec (d+1)) (b : ℝ) := if eligible a b then b else 0

private theorem section_eligible (a : Vec (d+1)) (b : ℝ) :
    eligible (sectionNormal a b) (sectionLevel a b) := by
  by_cases h : eligible a b
  · simpa only [sectionNormal,sectionLevel,ite_eq_left h] using h
  · simp only [sectionNormal,sectionLevel,ite_eq_right h]
    exact ⟨norm_ne_zero_iff.mp (by rw [axis_unit]; exact one_ne_zero),
      by rw [abs_zero]; exact norm_nonneg _⟩

section
variable {X A : Type} [Pack A] {view : X → A} {a : X → Vec (d+1)} {b : X → ℝ}

theorem Circuit.sectionNormal (ha : Circuit view a) (hb : Circuit view b) :
    Circuit view (fun x => sectionNormal (a x) (b x)) :=
  (ha.eligible hb).cond ha (Circuit.axis view d)

theorem Circuit.sectionLevel (ha : Circuit view a) (hb : Circuit view b) :
    Circuit view (fun x => sectionLevel (a x) (b x)) :=
  (ha.eligible hb).cond hb (Circuit.zero view)

end

def CapBest {ι : Type} [Fintype ι] (a : ι → Vec d) (b w : ι → ℝ) (z : Vec d × ℝ) :=
  ‖z.1‖ = 1 ∧ z.2 = caps a b w z.1 ∧ ∀ x, ‖x‖ = 1 → caps a b w x ≤ z.2

theorem cap_scan (a : Fin n → Vec (d+4)) (b w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (z : Fin n → Vec (d+3) × ℝ)
    (hz : ∀ i, CapBest
      (fun j => down (sectionNormal (a i) (b i)) (sectionLevel (a i) (b i)) (a j))
      (fun j => shiftBound (sectionNormal (a i) (b i)) (sectionLevel (a i) (b i)) (a j) (b j))
      w (z i)) :
    CapBest a b w (scan (axis,caps a b w axis) (List.finRange n)
      (fun i => retag (rim (sectionNormal (a i) (b i)) (sectionLevel (a i) (b i))) (z i))) := by
  let offer (i : Fin n) :=
    retag (rim (sectionNormal (a i) (b i)) (sectionLevel (a i) (b i))) (z i)
  let q := scan (axis,caps a b w axis) (List.finRange n) offer
  obtain ⟨hm,hinit,ht⟩ := scan_spec (axis,caps a b w axis) (List.finRange n) offer
  have valid : ‖q.1‖ = 1 ∧ q.2 = caps a b w q.1 := by
    rcases hm with he | ⟨i,_,he⟩
    · rw [show q = _ from he]
      exact ⟨axis_unit,rfl⟩
    · rw [show q = _ from he]
      have hi := section_eligible (a i) (b i)
      refine ⟨rim_unit hi.1 hi.2 (hz i).1, ?_⟩
      simp only [offer,retag,caps_atRim]
      exact (hz i).2.1
  refine ⟨valid.1,valid.2,fun x hx => ?_⟩
  rcases le_or_gt (caps a b w x) (caps a b w axis) with h | h
  · exact h.trans hinit
  have hd : 2 ≤ Module.finrank ℝ (Vec (d+4)) := by simp [Vec]
  obtain ⟨i,y,ha,hb,hy,he,hle⟩ := caps_frontier hd a b w hw hx axis_unit h
  obtain ⟨u,hu,rfl⟩ := rim_onto (by omega) ha hb hy he
  rw [caps_atRim] at hle
  have hi : eligible (a i) (b i) := ⟨ha,hb⟩
  have hmax := (hz i).2.2 u hu
  simp only [sectionNormal,sectionLevel,ite_eq_left hi] at hmax
  exact hle.trans (hmax.trans (ht i (List.mem_finRange i)))

theorem ball_scan (p : Fin n → Vec (d+3)) (r : Fin n → ℝ) (s : Fin n → Bool)
    (w : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, 0 ≤ w i)
    (z : Fin n → Vec (d+3) × ℝ)
    (hz : ∀ i, CapBest (anchorA p r s i) (anchorB p r s i) w (z i)) :
    let q := scan (0,balls p r s w 0) (List.finRange n)
      (fun i => retag (atSphere (p i) (r i)) (z i))
    q.2 = balls p r s w q.1 ∧ ∀ x, balls p r s w x ≤ q.2 := by
  let offer (i : Fin n) := retag (atSphere (p i) (r i)) (z i)
  obtain ⟨hm,hinit,ht⟩ := scan_spec (0,balls p r s w 0) (List.finRange n) offer
  intro q
  constructor
  · rcases hm with he | ⟨i,_,he⟩
    · rw [show q = _ from he]
    · rw [show q = _ from he]
      exact (hz i).2.1.trans (balls_atSphere (p i) (r i) p r s w hr (hz i).1).symm
  · intro x
    rcases le_or_gt (balls p r s w x) (balls p r s w 0) with h | h
    · exact h.trans hinit
    obtain ⟨i,y,hy,hle⟩ := balls_frontier p r s w hw h
    obtain ⟨u,hu,rfl⟩ := atSphere_onto hy
    rw [balls_atSphere _ _ p r s w hr hu] at hle
    exact hle.trans (((hz i).2.2 u hu).trans (ht i (List.mem_finRange i)))

end
end Lumii.Driver
