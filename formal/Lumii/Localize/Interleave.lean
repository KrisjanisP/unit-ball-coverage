import Lumii.Localize.Consume
import Lumii.Localize.Cursors

/-!
Use the shared-address tree directly. A call to `Pull` stops at the
first key beyond the cutoff without consuming it. `Emit` sends one
window to the recursive visitor, then resumes with the unconsumed tree
and the retained part of that window. Lists of windows are traces.
-/

open Lumii.SphereChart
namespace Lumii.Localize.Implicit.Cursor
noncomputable section

variable {n : ℕ} (v : Record n → ℝ) (B : Fin n → Space) (K : Axes) (j : Fin 3)

inductive Pull (v : Record n → ℝ) (B : Fin n → Space) (K : Axes) (j : Fin 3)
    (a : ℝ) : Tree n → List (Record n) → Tree n → ℕ → Prop where
  | done {t} (he : peek B K j t = none) : Pull v B K j a t [] t 0
  | above {t i} (he : peek B K j t = some i) (hi : a < v i) : Pull v B K j a t [] t 0
  | step {t i L u k} (he : peek B K j t = some i) (hi : v i ≤ a)
      (hs : Pull v B K j a (pop v B K j t) L u k) :
      Pull v B K j a t (i :: L) u (visits v B K j t + k)

inductive Emit (v : Record n → ℝ) (B : Fin n → Space) (K : Axes) (j : Fin 3) :
    Tree n → List (Record n) → List (List (Record n)) → ℕ → Prop where
  | done {t} (he : peek B K j t = none) : Emit v B K j t [] [] 0
  | step {t Q i r u k G l} (ha : Q.head?.or (peek B K j t) = some i)
      (hf : Pull v B K j (v i + 4) t r u k)
      (hs : Emit v B K j u ((Q ++ r).dropWhile (fun x => decide (v x ≤ v i + 2))) G l) :
      Emit v B K j t Q ((Q ++ r) :: G) (k+l)

theorem pull_of_fill {a : ℝ} {t : Tree n} {L u k}
    (h : Tournament.Fill v a (expand B K j t) L u k) :
    ∃ r, Pull v B K j a t L r k ∧ expand B K j r = u := by
  induction L generalizing t k with
  | nil =>
    cases h with
    | done he => exact ⟨_, .done ((peek_expand ..).symm.trans he), rfl⟩
    | above he hi => exact ⟨_, .above ((peek_expand ..).symm.trans he) hi, rfl⟩
  | cons i L ih =>
    cases h with
    | step he hi hs =>
      rw [← expand_pop] at hs
      obtain ⟨r,hr,hu⟩ := ih hs
      rw [visits_expand]
      exact ⟨r,.step ((peek_expand ..).symm.trans he) hi hr,hu⟩

theorem emit_of_consume {t : Tree n} {Q G k}
    (h : Tournament.Consume v (expand B K j t) Q G k) :
    Emit v B K j t Q G k := by
  induction G generalizing t Q k with
  | nil =>
    cases h with
    | done he => exact .done ((peek_expand ..).symm.trans he)
  | cons X G ih =>
    cases h with
    | step ha hf hs =>
      obtain ⟨r,hr,rfl⟩ := pull_of_fill v B K j hf
      rw [peek_expand] at ha
      exact .step ha hr (ih hs)

theorem emit_groups (p B : Fin n → Space)
    (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j)
    (K : Axes) (j : Fin 3) (U : List (Record n)) (hu : U.Nodup) :
    ∃ k, Emit (key p j) B K j (start p B K j U) [] (groups p B K j U) k ∧
      k ≤ (Tournament.height (setup p B K j U) + 1) * (sequence p B K j U).length := by
  obtain ⟨hv,_⟩ := Implicit.stage p B hg K j U hu
  obtain ⟨k,hk,hb⟩ := Tournament.consume_scan (key p j) _ [] hv
  refine ⟨k,emit_of_consume _ _ _ _ ?_,hb⟩
  rw [expand_start]
  exact hk

end
end Lumii.Localize.Implicit.Cursor
