import Lumii.Localize.Sort
import Lumii.Localize.Loop
import Lumii.Localize.Cost

/-!
One recursive level: sort by the current coordinate and visit its windows
left to right. Only the current child is on the row tape. The coefficient
is fixed before all inputs, including their label types and lengths.
-/

open Lumii.Driver Lumii.Driver.Build Lumii.PlaneCut.Ram Lumii.ScoreBound
namespace Lumii.Localize

def nodeCode (A : Type) [Pack A] {B : Type} [Pack B] (u : Net B ℝ) (peel child : Part) : Part :=
  (sortCode A u).seq ((saveCode A B).seq (loopCode A peel child))

theorem node_run (A : Type) [Pack A] {B : Type} [Pack B] (u : Net B ℝ)
    (peel child : Part) (P Q : ℕ) :
    ∃ c : ℕ, ∀ {I : Type} (b : I → B) (v : I → ℝ) (T : List I → ℕ) (f : List I → A → A),
      u.Rep b v → Peels A peel P b v → Consumes child Q b T f → (∀ L, L.length+1 ≤ T L) →
      Consumes (nodeCode A u peel child) c b
        (fun L => sorting L.length + ((strips v L).map T).sum)
        (fun L a => (strips v L).foldl (fun x U => f U x) a) := by
  obtain ⟨H,hs⟩ := sort_run A u
  obtain ⟨K,hk⟩ := save_run A B
  obtain ⟨M,hm⟩ := loop_run A B peel child P Q
  refine ⟨H+K+M,?_⟩
  intro I b v T f hv hp hq ht L a s
  have arrange := hs b v hv L a s
  have save := hk a ((ordered v L).map b) s
  rw [List.length_map] at save
  have loop := hm b v T f hp hq ht (ordered v L) a s
  have h := arrange.join (save.join loop)
  rw [(ordered_perm v L).length_eq] at h
  refine h.mono ?_ ?_
  · have hl := sorting_linear L.length
    rw [Nat.add_mul (H+K) M, Nat.add_mul H K]
    have h₁ := Nat.mul_le_mul_left H
      (Nat.le_add_right (sorting L.length) ((strips v L).map T).sum)
    have h₂ := Nat.mul_le_mul_left K
      (hl.trans (Nat.le_add_right _ ((strips v L).map T).sum))
    have h₃ := Nat.mul_le_mul_left M (Nat.add_le_add_right
      ((by omega : 1 ≤ L.length+1).trans hl) ((strips v L).map T).sum)
    exact (Nat.add_le_add h₁ (Nat.add_le_add h₂ h₃)).trans_eq (Nat.add_assoc ..).symm
  · rw [Nat.add_mul, Nat.add_mul]
    omega

def Implements (d : ℕ) (J : List (Fin (d+2))) (m : Part) : Prop :=
  ∃ c : ℕ, ∀ {I : Type} (p : I → Point (d+2)) (w : I → ℝ), (∀ i, 0 ≤ w i) →
    Consumes m c (input p w) (work p J) (fun L => sweep d p w (leaves p J L))

def keyNet {D : ℕ} (j : Fin D) : Net (BallRow D) ℝ :=
  (Net.refl (BallRow D)).fst.coord j

theorem node_step {d : ℕ} (j : Fin (d+2)) (J : List (Fin (d+2))) {peel child : Part}
    (hpeel : ∃ P : ℕ, ∀ {I : Type} (b : I → BallRow (d+2)) (v : I → ℝ),
      (keyNet j).Rep b v → Peels (Winner (d+2)) peel P b v)
    (hc : Implements d J child) :
    Implements d (j::J) (nodeCode (Winner (d+2)) (keyNet j) peel child) := by
  obtain ⟨P,hP⟩ := hpeel
  obtain ⟨Q,hQ⟩ := hc
  obtain ⟨C,h⟩ := node_run (Winner (d+2)) (keyNet j) peel child P Q
  refine ⟨C*5,?_⟩
  intro I p w hw L a s
  let v (i : I) := p i j
  have hv : (keyNet j).Rep (input p w) v := (Net.Rep.refl (input p w)).fst.coord j
  have hr := h (input p w) v (work p J) (fun X => sweep d p w (leaves p J X)) hv
    (hP _ _ hv) (hQ p w hw) (work_linear p J) L a s
  simp only [leaves, sweep, List.foldl_flatMap]
  refine hr.mono ?_ ?_
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (step_work p j J L)
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

end Lumii.Localize
