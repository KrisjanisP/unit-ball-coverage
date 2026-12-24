import Lumii.Localize.Flow

/-!
Structural space during a controller transition. Count both stacks of frames,
temporary records, and one slot per external transfer (plus call setup).
Directory tails stay shared. The primitive store and execution are separate;
these charges do not model an implementation of the controller.
-/

open Lumii.SphereChart Lumii.Driver Lumii.Driver.Consensus
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
open Flat.Exchange
namespace Lumii.Localize.Implicit.Addressed.Flow
noncomputable section
open scoped Classical

variable {n b : ℕ} {R : Flat.ROM} {p q : Fin n → Space} {u v w : State n b}
  {e t d s l : ℕ}

/-- Reserve the input and a fresh tournament on entry, or mapped edges at a
leaf. A gather reserves both alternatives: one winner path and a full updated
tree, plus the reversed prefix, assembled window and retained suffix. Trees
cost two slots per node, as in `Frame.size`. One slot covers fixed overhead. -/
def scratch (p : Fin n → Space) : State n b → ℕ
  | .run (.enter (j :: _) (D :: _) U :: _) _ _ =>
      U.length + 2 * nodes (start p j (fetch D) U) + 1
  | .run (.enter _ _ U :: _) _ _ => (U.map tip).length + 1
  | .run (.gather j _ D _ a t Q rev :: _) _ _ =>
      let W := Q ++ rev.reverse
      let rest := W.dropWhile (fun z => decide (key p j z.1 ≤ a + 2))
      visits (key p j) (fetch D) t + 2 * nodes (pop (key p j) (fetch D) t) +
        rev.reverse.length + W.length + rest.length + 1
  | _ => 1

theorem visits_bounds (v : Record n → ℝ) (get : Tag n → ℕ → Option (Tag n)) (t : Tree n) :
    1 ≤ visits v get t ∧ visits v get t ≤ nodes t := by
  induction t with
  | leaf => exact ⟨le_rfl, le_rfl⟩
  | branch x left right il ir =>
    rw [visits, nodes]
    split <;> omega

private theorem gather_scratch (p : Fin n → Space) (j : Fin 3) (J : Axes) (D : Table)
    (Ds : List Table) (a : ℝ) (t : Tree n) (Q rev : List (Tag n)) (S : List (Frame n))
    (z : Winner 3) (x : Store b) :
    let u := State.run (.gather j J D Ds a t Q rev :: S) z x
    scratch p u ≤ 3 * u.size + 1 := by
  have hv := (visits_bounds (key p j) (fetch D) t).2
  have hd := List.length_dropWhile_le (fun z => decide (key p j z.1 ≤ a + 2)) (Q ++ rev.reverse)
  simp only [scratch, nodes_pop, State.size, load_cons, Frame.size,
    List.length_append, List.length_reverse] at hd ⊢
  omega

theorem Step.scratch_le (h : Step R p q u v e t d) :
    scratch p u ≤ 3 * max u.size v.size + 1 := by
  cases h with
  | take | descend =>
    refine (gather_scratch _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_left _ _)) _
  | enter | done | beginWindow | leaf | report =>
    simp only [scratch, State.size, load_cons, Frame.size, List.length_map]
    omega

private theorem scan_length {L : List ℕ} (h : ∀ i ∈ L, i < 4*b) (hn : L.Nodup) :
    L.length ≤ 4*b := by
  have hs : L.toFinset ⊆ Finset.range (4*b) :=
    fun i hi => Finset.mem_range.mpr (h i (List.mem_toFinset.mp hi))
  simpa only [List.toFinset_card_of_nodup hn, Finset.card_range] using Finset.card_le_card hs

/-- Distinctness is required within each scan, not across the two scans. -/
theorem call_scan_bounds {U : PlaneCut.Ram.Rewrite.Stacks} {x y : Store b}
    (h : Call R U x y t) :
    (reloadWrites U).length ≤ 4*b ∧ (readAddresses y).length ≤ 4*b := by
  obtain ⟨_, _, hw, hn, hr, hm, _⟩ := h
  exact ⟨by simpa only [List.length_map] using scan_length hw hn, scan_length hr hm⟩

private theorem call_traffic_le {U : PlaneCut.Ram.Rewrite.Stacks} {x y : Store b}
    (h : Call R U x y t) : traffic U y ≤ 8*b + 1 := by
  obtain ⟨hw, hr⟩ := call_scan_bounds h
  unfold traffic
  omega

theorem Step.traffic_le (h : Step R p q u v e t d) : d ≤ 8*b + 1 := by
  cases h with
  | leaf _ run | report run => exact call_traffic_le run
  | _ => exact Nat.zero_le _

theorem Step.events_pos (h : Step R p q u v e t d) : 1 ≤ e := by
  cases h with
  | @enter j J D Ds U =>
    have hn : 1 ≤ nodes (start p j (fetch D) U) := by
      cases start p j (fetch D) U <;> simp only [nodes] <;> omega
    omega
  | take => exact (visits_bounds _ _ _).1
  | _ => omega

theorem Step.space_le (h : Step R p q u v e t d) (hu : u.size ≤ s) (hv : v.size ≤ s) :
    u.size + v.size + scratch p u + d ≤ 5*s + 8*b + 2 := by
  have hs := h.scratch_le
  have hd := h.traffic_le
  omega

/-- A path with the original state ceilings and an additional simultaneous
space ceiling `m`. Even the terminal state must fit. -/
inductive Fits {n b : ℕ} (R : Flat.ROM) (p q : Fin n → Space) :
    State n b → State n b → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | nil {u : State n b} {s l m} (hs : u.size ≤ s) (hl : u.depth ≤ l) (hm : u.size ≤ m) :
      Fits R p q u u 0 0 0 s l m
  | cons {u v w : State n b} {e t d e' t' d' s l m}
      (hs : u.size ≤ s) (hl : u.depth ≤ l)
      (step : Step R p q u v e t d) (hm : u.size + v.size + scratch p u + d ≤ m)
      (tail : Fits R p q v w e' t' d' s l m) :
      Fits R p q u w (e + e') (t + t') (d + d') s l m

private theorem source_size (h : Path R p q u v e t d s l) : u.size ≤ s := by
  cases h with
  | nil hs | cons hs => exact hs

theorem Path.fits (h : Path R p q u v e t d s l) :
    Fits R p q u v e t d s l (5*s + 8*b + 2) := by
  induction h with
  | nil hs hl => exact .nil hs hl (by omega)
  | cons hs hl step tail ih => exact .cons hs hl step (step.space_le hs (source_size tail)) ih

end
end Lumii.Localize.Implicit.Addressed.Flow
