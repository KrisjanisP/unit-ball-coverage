import Lumii.Localize.Flow

/-!
The controller determines the next state and all three charges. A complete
path bounds any prefix from its source, regardless of the prefix allowances.
-/

open Lumii.SphereChart Lumii.Driver Lumii.Driver.Consensus
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
open Flat.Exchange
namespace Lumii.Localize.Implicit.Addressed.Flow
noncomputable section
open scoped Classical

variable {n b : ℕ} {R : Flat.ROM} {p q : Fin n → Space} {u v v' : State n b}
  {y y' : Store b} {e t d e' t' d' s l s' l' : ℕ}

theorem Step.unique (h : Step R p q u v e t d) (h' : Step R p q u v' e' t' d') :
    v = v' ∧ e = e' ∧ t = t' ∧ d = d' := by
  cases h with
  | enter =>
    cases h'
    exact ⟨rfl,rfl,rfl,rfl⟩
  | done he =>
    cases h' with
    | done => exact ⟨rfl,rfl,rfl,rfl⟩
    | beginWindow ha => simp [he] at ha
  | beginWindow ha =>
    cases h' with
    | done he => simp [he] at ha
    | beginWindow ha' =>
      obtain rfl := Option.some.inj (ha.symm.trans ha')
      exact ⟨rfl,rfl,rfl,rfl⟩
  | take he hi =>
    cases h' with
    | take he' =>
      obtain rfl := Option.some.inj (he.symm.trans he')
      exact ⟨rfl,rfl,rfl,rfl⟩
    | descend hd =>
      rcases hd with hn | ⟨i,he',hi'⟩
      · simp [hn] at he
      obtain rfl := Option.some.inj (he.symm.trans he')
      exact (not_lt_of_ge hi hi').elim
  | descend hd =>
    cases h' with
    | descend => exact ⟨rfl,rfl,rfl,rfl⟩
    | take he hi =>
      rcases hd with hn | ⟨i,he',hi'⟩
      · simp [hn] at he
      obtain rfl := Option.some.inj (he.symm.trans he')
      exact (not_lt_of_ge hi hi').elim
  | leaf _ run =>
    cases h' with
    | leaf _ run' =>
      obtain ⟨rfl,rfl⟩ := call_unique run run'
      exact ⟨rfl,rfl,rfl,rfl⟩
  | report run =>
    cases h' with
    | report run' =>
      obtain ⟨rfl,rfl⟩ := call_unique run run'
      exact ⟨rfl,rfl,rfl,rfl⟩

theorem no_step_halt : ¬ Step R p q (.halt y) v e t d := by
  intro h
  cases h

theorem Path.halt_unique (h : Path R p q u (.halt y) e t d s l)
    (h' : Path R p q u (.halt y') e' t' d' s' l') :
    y = y' ∧ e = e' ∧ t = t' ∧ d = d' := by
  generalize hw : (State.halt y : State n b) = w at h
  induction h generalizing e' t' d' with
  | nil =>
    cases hw
    cases h' with
    | nil => exact ⟨rfl,rfl,rfl,rfl⟩
    | cons _ _ step => exact (no_step_halt step).elim
  | cons _ _ step _ ih =>
    cases h' with
    | nil => exact (no_step_halt step).elim
    | cons _ _ step' tail' =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := step.unique step'
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih tail' hw
      exact ⟨rfl,rfl,rfl,rfl⟩

theorem Path.prefix_bound (h : Path R p q u (.halt y) e t d s l)
    (h' : Path R p q u v e' t' d' s' l') :
    Path R p q u v e' t' d' s l ∧ e' ≤ e ∧ t' ≤ t ∧ d' ≤ d := by
  generalize hw : (State.halt y : State n b) = w at h
  induction h generalizing e' t' d' with
  | nil hs hl =>
    cases hw
    cases h' with
    | nil => exact ⟨.nil hs hl, le_rfl, le_rfl, le_rfl⟩
    | cons _ _ step => exact (no_step_halt step).elim
  | cons hs hl step _ ih =>
    cases h' with
    | nil => exact ⟨.nil hs hl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    | cons _ _ step' tail' =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := step.unique step'
      obtain ⟨tail,he,ht,hd⟩ := ih tail' hw
      exact ⟨.cons hs hl step tail, Nat.add_le_add_left he _,
        Nat.add_le_add_left ht _, Nat.add_le_add_left hd _⟩

end
end Lumii.Localize.Implicit.Addressed.Flow
