import Lumii.Localize.Transient

/-!
Structural disposal charge for the exhausted tournament discarded by `Step.done`.
This accounting does not model physical deallocation.
-/

open Lumii.SphereChart Lumii.Driver Lumii.Driver.Consensus
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
open Flat.Exchange
namespace Lumii.Localize.Implicit.Addressed.Flow
noncomputable section
open scoped Classical

variable {n b : ℕ} {R : Flat.ROM} {p q : Fin n → Space} {u v : State n b}
  {e t d s l r : ℕ}

/-- Two slots per discarded tournament node, charged only at an exhausted
loop with no queued tags. -/
def release : State n b → ℕ
  | .run (.loop _ _ D _ t [] :: _) _ _ =>
      match peek (fetch D) t with
      | none => 2 * nodes t
      | some _ => 0
  | _ => 0

theorem Step.release_le (h : Step R p q u v e t d) :
    release u + v.size ≤ u.size + 2 * e := by
  cases h with
  | enter | leaf | report =>
    simp only [release, State.size, load_cons, Frame.size, List.length_nil]
    omega
  | done he =>
    simp only [release, he, State.size, load_cons, Frame.size, List.length_nil]
    omega
  | @beginWindow j J D Ds t Q i S a x ha =>
    cases Q with
    | nil =>
      have he : peek (fetch D) t = some i := ha
      simp only [release, he, State.size, load_cons, Frame.size, List.length_nil]
      omega
    | cons =>
      simp only [release, State.size, load_cons, Frame.size, List.length_nil]
      omega
  | @take j J D Ds a t Q rev i S z x he hi =>
    have hv := (visits_bounds (key p j) (fetch D) t).1
    simp only [release, State.size, load_cons, Frame.size, nodes_pop, List.length_cons]
    omega
  | @descend j J D Ds a t Q rev S z x he =>
    have hd := List.length_dropWhile_le
      (fun z => decide (key p j z.1 ≤ a + 2)) (Q ++ rev.reverse)
    simp only [release, State.size, load_cons, Frame.size,
      List.length_append, List.length_reverse] at hd ⊢
    omega

/-- A path with the exact sum of the structural release charges of its steps. -/
inductive ReleasePath {n b : ℕ} (R : Flat.ROM) (p q : Fin n → Space) :
    State n b → State n b → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | nil {u : State n b} {s l} (hs : u.size ≤ s) (hl : u.depth ≤ l) :
      ReleasePath R p q u u 0 0 0 s l 0
  | cons {u v w : State n b} {e t d e' t' d' s l r}
      (hs : u.size ≤ s) (hl : u.depth ≤ l)
      (step : Step R p q u v e t d) (tail : ReleasePath R p q v w e' t' d' s l r) :
      ReleasePath R p q u w (e + e') (t + t') (d + d') s l (release u + r)

theorem ReleasePath.erase (h : ReleasePath R p q u v e t d s l r) :
    Path R p q u v e t d s l := by
  induction h with
  | nil hs hl => exact .nil hs hl
  | cons hs hl step _ ih => exact .cons hs hl step ih

theorem Path.withRelease (h : Path R p q u v e t d s l) :
    ∃ r, ReleasePath R p q u v e t d s l r ∧ r + v.size ≤ u.size + 2 * e := by
  induction h with
  | nil hs hl => exact ⟨0, .nil hs hl, by omega⟩
  | cons hs hl step _ ih =>
    obtain ⟨r, hr, hle⟩ := ih
    exact ⟨_, .cons hs hl step hr, by have hstep := step.release_le; omega⟩

/-- On empty input, entry still builds a three-node tournament, which is
discarded at the very next step. -/
theorem empty_enter_done (p q : Fin 0 → Space) (j : Fin 3) (J : Axes) (D : Table)
    (Ds : List Table) (a : Winner 3) (x : Store b) :
    ReleasePath R p q (.run [.enter (j :: J) (D :: Ds) []] a x) (.run [] a x)
      4 0 0 7 1 6 := by
  let T := start p j (fetch D) []
  let w : State 0 b := .run [.loop j J D Ds T []] a x
  have henter : Step R p q (.run [.enter (j :: J) (D :: Ds) []] a x) w 3 0 0 := .enter
  have hdone : Step R p q w (.run [] a x) 1 0 0 := .done (show peek (fetch D) T = none from rfl)
  have hw : w.size ≤ 7 := le_rfl
  exact .cons (by change 1 ≤ 7; omega) le_rfl henter
    (.cons hw le_rfl hdone (.nil (Nat.zero_le _) (Nat.zero_le _)))

end
end Lumii.Localize.Implicit.Addressed.Flow
