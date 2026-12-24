import Lumii.Localize.Flow
import Lumii.Localize.WidthTables

/-!
Every prefix of the addressed controller keeps at most three coordinates
per tag, including in suspended trees. Directory lists are suffixes of the
original shared tables. These are structural bounds, not an implementation
of the controller.
-/

open Lumii.SphereChart Lumii.Driver Lumii.Driver.Consensus
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
open Flat.Exchange
namespace Lumii.Localize.Implicit.Addressed.Flow
noncomputable section
open scoped Classical

variable {n b : ℕ} {B p q : Fin n → Space} {j : Fin 3} {J : Axes}
  {D : Table} {Ds : List Table} {U Q rev : List (Tag n)}

def TagWidths (U : List (Tag n)) : Prop := ∀ u ∈ U, u.1.2.length ≤ 3

/-- Leaves retain the cursor's parent; branches cache an optional winner. -/
def TreeWidth : Tree n → Prop
  | .leaf none => True
  | .leaf (some (u,_)) => u.1.2.length ≤ 3
  | .branch x l r => (∀ u, x = some u → u.1.2.length ≤ 3) ∧ TreeWidth l ∧ TreeWidth r

theorem peek_width (hd : PoolWidth D) {t : Tree n} (ht : TreeWidth t) :
    ∀ u, peek (fetch D) t = some u → u.1.2.length ≤ 3 := by
  cases t with
  | leaf s =>
    rcases s with _ | ⟨u,i⟩
    · simp [peek]
    · exact fun _ h => fetch_width hd h
  | branch => exact ht.1

theorem pair_width (v : Record n → ℝ) (hd : PoolWidth D) {l r : Tree n}
    (hl : TreeWidth l) (hr : TreeWidth r) : TreeWidth (pair v (fetch D) l r) := by
  simp only [pair,TreeWidth]
  refine ⟨?_,hl,hr⟩
  split
  · exact peek_width hd hl
  · exact peek_width hd hr

theorem pop_width (v : Record n → ℝ) (hd : PoolWidth D) {t : Tree n}
    (ht : TreeWidth t) : TreeWidth (pop v (fetch D) t) := by
  induction t with
  | leaf s => rcases s with _ | ⟨u,i⟩ <;> exact ht
  | branch x l r il ir =>
    obtain ⟨_,hl,hr⟩ := ht
    rw [pop]
    split
    · exact pair_width v hd (il hl) hr
    · exact pair_width v hd hl (ir hr)

theorem fill_width (v : Record n → ℝ) (hd : PoolWidth D) (h : ℕ) (hu : TagWidths U) :
    TreeWidth (fill v (fetch D) h U).1 ∧ TagWidths (fill v (fetch D) h U).2 := by
  induction h generalizing U with
  | zero =>
    cases U with
    | nil => exact ⟨trivial,hu⟩
    | cons u U => exact List.forall_mem_cons.mp hu
  | succ h ih =>
    obtain ⟨hl,hu'⟩ := ih hu
    obtain ⟨hr,hu''⟩ := ih hu'
    exact ⟨pair_width v hd hl hr,hu''⟩

theorem start_width (p : Fin n → Space) (j : Fin 3) (hd : PoolWidth D)
    (hu : TagWidths U) : TreeWidth (start p j (fetch D) U) :=
  (fill_width (key p j) hd (Nat.log 2 U.length + 1) hu).1

/-- Both temporary lists and the retained suffix in a descent. -/
theorem window_width (hq : TagWidths Q) (hr : TagWidths rev) (drop : Tag n → Bool) :
    TagWidths rev.reverse ∧ TagWidths (Q ++ rev.reverse) ∧
      TagWidths ((Q ++ rev.reverse).dropWhile drop) := by
  have hr' : TagWidths rev.reverse := fun u h => hr u (List.mem_reverse.mp h)
  have hw : TagWidths (Q ++ rev.reverse) := List.forall_mem_append.mpr ⟨hq,hr'⟩
  exact ⟨hr',hw,fun u h => hw u (List.dropWhile_subset drop h)⟩

def LevelWidth (B : Fin n → Space) (J : Axes) (Ds : List Table) : Prop :=
  J.length ≤ 3 ∧ Ds.length ≤ 3 ∧ Ds <:+ tables B [] (List.finRange 3)

theorem LevelWidth.tail (h : LevelWidth B (j :: J) (D :: Ds)) : LevelWidth B J Ds :=
  ⟨(List.suffix_cons j J).length_le.trans h.1, (List.suffix_cons D Ds).length_le.trans h.2.1,
    (List.suffix_cons D Ds).trans h.2.2⟩

theorem LevelWidth.pool (h : LevelWidth B (j :: J) (D :: Ds)) : PoolWidth D :=
  pool_width (h.2.2.subset List.mem_cons_self)

/-- Count the current axis and table as well as their tails. -/
def Frame.Width (B : Fin n → Space) : Frame n → Prop
  | .enter J Ds U => LevelWidth B J Ds ∧ TagWidths U
  | .loop j J D Ds t Q => LevelWidth B (j :: J) (D :: Ds) ∧ TreeWidth t ∧ TagWidths Q
  | .gather j J D Ds _ t Q rev =>
    LevelWidth B (j :: J) (D :: Ds) ∧ TreeWidth t ∧ TagWidths Q ∧ TagWidths rev

def State.Width (B : Fin n → Space) : State n b → Prop
  | .run S _ _ => ∀ f ∈ S, Frame.Width B f
  | .halt _ => True

variable {R : Flat.ROM} {u v : State n b} {e t d s l : ℕ}

theorem Step.preserve_width (h : Step R p q u v e t d) (hu : u.Width B) : v.Width B := by
  cases h <;> simp only [State.Width,List.forall_mem_cons,Frame.Width] at hu ⊢
  case enter =>
    obtain ⟨⟨hl,hU⟩,hs⟩ := hu
    exact ⟨⟨hl,start_width _ _ hl.pool hU,by simp [TagWidths]⟩,hs⟩
  case done => exact hu.2
  case beginWindow =>
    obtain ⟨⟨hl,ht,hq⟩,hs⟩ := hu
    exact ⟨⟨hl,ht,hq,by simp [TagWidths]⟩,hs⟩
  case take he _ =>
    obtain ⟨⟨hl,ht,hq,hr⟩,hs⟩ := hu
    exact ⟨⟨hl,pop_width _ hl.pool ht,hq,
      List.forall_mem_cons.mpr ⟨peek_width hl.pool ht _ he,hr⟩⟩,hs⟩
  case descend j J D Ds a t Q rev S z x he =>
    obtain ⟨⟨hl,ht,hq,hr⟩,hs⟩ := hu
    obtain ⟨_,hw,hsuf⟩ := window_width hq hr (fun u => decide (key p j u.1 ≤ a + 2))
    exact ⟨⟨hl.tail,hw⟩,⟨hl,ht,hsuf⟩,hs⟩
  case leaf => exact hu.2

theorem Path.preserve_width (h : Path R p q u v e t d s l) (hu : u.Width B) : v.Width B := by
  induction h with
  | nil => exact hu
  | cons _ _ step _ ih => exact ih (step.preserve_width hu)

/-- No completion, separation or injectivity hypothesis. The directory
bound also applies to tables not currently referenced by the controller. -/
theorem Path.widths {a : Winner 3} {x : Store b}
    (h : Path R p q (.run [.enter (List.finRange 3) (tables B [] (List.finRange 3))
      (initial n)] a x) v e t d s l) :
    v.Width B ∧ ∀ D ∈ tables B [] (List.finRange 3), PoolWidth D := by
  refine ⟨h.preserve_width ?_,fun _ hd => pool_width hd⟩
  simp only [State.Width,List.forall_mem_cons,Frame.Width]
  refine ⟨⟨⟨by simp,by simp [tables_length],List.suffix_refl _⟩,?_⟩,by simp⟩
  intro u hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  exact Nat.zero_le _

end
end Lumii.Localize.Implicit.Addressed.Flow
