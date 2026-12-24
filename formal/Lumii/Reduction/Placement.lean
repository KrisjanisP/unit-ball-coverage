import Lumii.Reduction.BallRim
import Lumii.Reduction.CapBase
import Lumii.Reduction.PlaneBase

/-!
Repeated boundary restriction, with one order fixed for the entire
input. Every recursive call keeps all the labels. Noneligible rows repeat
the representative; this is convenient for a counted loop.
-/

open scoped InnerProductSpace Classical
open Lumii.SphereChart

namespace Lumii.Reduction
noncomputable section

variable {ι : Type} [Fintype ι] {d : ℕ}

def capProbe (a : ι → Vec (d+1)) (b : ι → ℝ) : Search ι (Vec (d+1)) :=
  .probe axis (fun i => b i ≤ ⟪a i,axis⟫_ℝ)

def eligible (a : Vec d) (b : ℝ) : Prop := a ≠ 0 ∧ |b| ≤ ‖a‖

def restrictA (a : ι → Vec (d+1)) (b : ι → ℝ) (i j : ι) :=
  down (a i) (b i) (a j)

def restrictB (a : ι → Vec (d+1)) (b : ι → ℝ) (i j : ι) :=
  shiftBound (a i) (b i) (a j) (b j)

/-- In `d+3` coordinates the recursion ends after exactly `d` reductions
along each full branch, even for tangent and coincident tests. -/
def sphere (L : List ι) : (d : ℕ) → (ι → Vec (d+3)) → (ι → ℝ) → Search ι (Vec (d+3))
  | 0, a, b => capBase L a b
  | d+1, a, b =>
    .loop (capProbe a b) L fun i =>
      if eligible (a i) (b i) then
        (sphere L d (restrictA a b i) (restrictB a b i)).map (rim (a i) (b i))
      else capProbe a b

theorem sphere_spec (L : List ι) (hL : ∀ i, i ∈ L) (d : ℕ) (a : ι → Vec (d+3))
    (b w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let r := (sphere L d a b).run w
    ‖r.1‖ = 1 ∧ r.2 = caps a b w r.1 ∧ ∀ x, ‖x‖ = 1 → caps a b w x ≤ r.2 := by
  induction d generalizing b with
  | zero => exact capBase_spec L hL a b w hw
  | succ d ih =>
    let child (i : ι) := sphere L d (restrictA a b i) (restrictB a b i)
    let body (i : ι) := if eligible (a i) (b i) then (child i).map (rim (a i) (b i))
      else capProbe a b
    let r := (Search.loop (capProbe a b) L body).run w
    have hp : (capProbe a b).run w = (axis,caps a b w axis) := by
      simp [capProbe, Search.run, caps, sumAt, select]
    have hc (i : ι) (hi : eligible (a i) (b i)) :
        (body i).run w = retag (rim (a i) (b i)) ((child i).run w) := by
      simp only [body, ite_eq_left hi, Search.run_map]
    obtain ⟨hm,hinit,ht⟩ := Search.loop_spec w (capProbe a b) L body
    rw [sphere]
    change ‖r.1‖ = 1 ∧ r.2 = caps a b w r.1 ∧ _
    have valid : ‖r.1‖ = 1 ∧ r.2 = caps a b w r.1 := by
      rcases hm with he | ⟨i,_,he⟩
      · change r = _ at he
        rw [he,hp]
        exact ⟨axis_unit,rfl⟩
      change r = _ at he
      by_cases hi : eligible (a i) (b i)
      · obtain ⟨hu,hw',_⟩ := ih (restrictA a b i) (restrictB a b i)
        rw [he,hc i hi]
        refine ⟨rim_unit hi.1 hi.2 hu, ?_⟩
        simp only [retag,caps_atRim]
        exact hw'
      · simp only [he,body,ite_eq_right hi,hp]
        exact ⟨axis_unit,trivial⟩
    refine ⟨valid.1,valid.2,fun x hx => ?_⟩
    rcases le_or_gt (caps a b w x) (caps a b w axis) with h | h
    · rw [hp] at hinit
      exact h.trans hinit
    have hd : 2 ≤ Module.finrank ℝ (Vec (d+1+3)) := by simp [Vec]
    obtain ⟨i,y,ha,hb,hy,he,hle⟩ := caps_frontier hd a b w hw hx axis_unit h
    obtain ⟨z,hz,rfl⟩ := rim_onto (by omega) ha hb hy he
    rw [caps_atRim] at hle
    have hwin := ht i (hL i)
    rw [hc i ⟨ha,hb⟩] at hwin
    exact hle.trans (((ih (restrictA a b i) (restrictB a b i)).2.2 z hz).trans hwin)

def anchorA (p : ι → Vec d) (r : ι → ℝ) (s : ι → Bool) (i j : ι) :=
  ballNormal (p i) (r i) (p j) (s j)

def anchorB (p : ι → Vec d) (r : ι → ℝ) (s : ι → Bool) (i j : ι) :=
  ballThreshold (p i) (r i) (p j) (r j) (s j)

/-- `place L d` handles all closed ball and exterior tests in dimension `d+2`. -/
def place (L : List ι) : (d : ℕ) → (ι → Vec (d+2)) → (ι → ℝ) → (ι → Bool) →
    Search ι (Vec (d+2))
  | 0, p, r, s => planeBase L p r s
  | d+1, p, r, s =>
    .loop (.probe 0 (fun i => ballHit (p i) (r i) (s i) 0)) L fun i =>
      (sphere L d (anchorA p r s i) (anchorB p r s i)).map (atSphere (p i) (r i))

theorem place_spec (L : List ι) (hL : ∀ i, i ∈ L) (d : ℕ) (p : ι → Vec (d+2))
    (r : ι → ℝ) (s : ι → Bool) (w : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hw : ∀ i, 0 ≤ w i) :
    let a := (place L d p r s).run w
    a.2 = balls p r s w a.1 ∧ ∀ x, balls p r s w x ≤ a.2 := by
  cases d with
  | zero => exact planeBase_spec L hL p r s w hr hw
  | succ d =>
    let first : Search ι (Vec (d+3)) := .probe 0 (fun i => ballHit (p i) (r i) (s i) 0)
    let child (i : ι) := sphere L d (anchorA p r s i) (anchorB p r s i)
    let body (i : ι) := (child i).map (atSphere (p i) (r i))
    let a := (Search.loop first L body).run w
    have h0 : first.run w = (0,balls p r s w 0) := rfl
    have hchild (i : ι) := sphere_spec L hL d (anchorA p r s i) (anchorB p r s i) w hw
    obtain ⟨hm,hinit,ht⟩ := Search.loop_spec w first L body
    rw [place]
    change a.2 = balls p r s w a.1 ∧ ∀ x, balls p r s w x ≤ a.2
    constructor
    · rcases hm with he | ⟨i,_,he⟩
      · rw [show a = first.run w from he,h0]
      · obtain ⟨hu,he',_⟩ := hchild i
        simp only [show a = _ from he,body,Search.run_map]
        exact he'.trans (balls_atSphere (p i) (r i) p r s w hr hu).symm
    · intro x
      rcases le_or_gt (balls p r s w x) (balls p r s w 0) with h | h
      · exact h.trans hinit
      obtain ⟨i,y,hy,hle⟩ := balls_frontier p r s w hw h
      obtain ⟨z,hz,rfl⟩ := atSphere_onto hy
      rw [balls_atSphere _ _ p r s w hr hz] at hle
      have hwin := ht i (hL i)
      simp only [body,Search.run_map] at hwin
      exact hle.trans (((hchild i).2.2 z hz).trans hwin)

end
end Lumii.Reduction
