import Lumii.PlaneCut.Ram.Unroll.Assembly
import Lumii.PlaneCut.Trace.Static.CellMasks
import Lumii.PlaneCut.Trace.Static.PairMasks

/-!
The explicit plotter is a theoretical construction: its length dispatcher alone
forces more than `2^76` instructions in the generated part. These bounds are
proved from the parameter contract and the shape of the compiler, without
evaluating the production constants or enumerating the ROM.
-/

namespace Lumii.PlaneCut.Ram.Unroll
open Rewrite

private theorem three_le_draw_budget {K : Type} (C : Reduce.Catalogue K)
    (hA : 0 < C.A) : 3 ≤ C.tune.j := by
  have hr : 0 < C.tune.ρ := (by decide : 0 < 2).trans_le C.tune.ratio
  have he : 1 ≤ C.envelope := by
    unfold Reduce.Catalogue.envelope
    exact Nat.mul_pos hA (pow_pos (by positivity) _)
  have hp : 1 ≤ C.tune.ρ ^ (4 * C.h) := Nat.one_le_pow _ _ hr
  have hfour : 4 ≤ 4 * (C.envelope * C.tune.ρ ^ (4 * C.h)) :=
    Nat.mul_le_mul_left 4 (Nat.mul_le_mul he hp)
  have hb := C.tune.budget
  by_contra! hj
  have hu : 2 ^ C.tune.j ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem ratio_gt_of_accepts {ρ j : ℕ} (hr : 0 < ρ) (hj : 3 ≤ j)
    (h : Reduce.accepts ρ j) : 3072 < ρ := by
  let t := 4 * ρ * j
  have ht : 12 * ρ ≤ t := calc
    12 * ρ = 4 * ρ * 3 := by ring
    _ ≤ t := Nat.mul_le_mul_left _ hj
  have hmin : 64 * ρ * (1 + 12 * ρ) + 16 * (12 * ρ)^2 ≤ ρ^3 := by
    refine le_trans ?_ (show 64 * ρ * (1 + t) + 16 * t^2 ≤ ρ^3 from h)
    gcongr
  have hstrict : ρ^2 * 3072 < ρ^2 * ρ := calc
    ρ^2 * 3072 < ρ^2 * 3072 + 64 * ρ :=
      Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) hr)
    _ = 64 * ρ * (1 + 12 * ρ) + 16 * (12 * ρ)^2 := by ring
    _ ≤ ρ^3 := hmin
    _ = ρ^2 * ρ := pow_succ _ _
  exact Nat.lt_of_mul_lt_mul_left hstrict

/-- Every chosen ratio for a positive mask bound is at least `2^12`. -/
theorem tune_ratio_ge {K : Type} (C : Reduce.Catalogue K) (hA : 0 < C.A) :
    4096 ≤ C.tune.ρ := by
  have hr : 0 < C.tune.ρ := (by decide : 0 < 2).trans_le C.tune.ratio
  have ha := (Reduce.accepts_iff hr C.tune.j).mpr C.tune.coefficient
  have hlo := ratio_gt_of_accepts hr (three_le_draw_budget C hA) ha
  have hv : 2^11 < 2 ^ Nat.find C.terminates :=
    lt_of_le_of_lt (by decide : 2^11 ≤ 3072) hlo
  have hv' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hv
  change 2^12 ≤ 2 ^ Nat.find C.terminates
  exact Nat.pow_le_pow_right (by decide) hv'

/-- The root capacity exceeds `2^76` even before the compiler unrolls it. -/
theorem tune_root_capacity_gt {K : Type} (C : Reduce.Catalogue K) (hA : 0 < C.A) :
    2^76 < 2 ^ (C.rootExp C.tune.ρ) := by
  have hlo : (128 * 4096)^4 ≤ (128 * C.tune.ρ)^4 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 128 (tune_ratio_ge C hA)) _
  calc
    2^76 = (128 * 4096)^4 := by decide
    _ ≤ (128 * C.tune.ρ)^4 := hlo
    _ < C.limit + (128 * C.tune.ρ)^4 := Nat.lt_add_of_pos_left C.limit_pos
    _ ≤ 2 ^ (C.rootExp C.tune.ρ) := Nat.le_pow_clog (by decide) _

private theorem catalogue_A_pos {K : Type} (C : Reduce.Catalogue K) {E : Set K}
    (hE : C.query E) : 0 < C.A := by
  obtain ⟨U, hU, _⟩ := C.covers [] E hE
  have hs : (C.masks []).card ≤ C.A := by simpa using C.size []
  exact (Finset.card_pos.mpr ⟨U, hU⟩).trans_le hs

private theorem production_A_pos : 0 < Trace.catalogue.A :=
  catalogue_A_pos Trace.catalogue (Trace.geometric.child (Trapezoid.square 1))

theorem stopped_ratio_ge : 4096 ≤ Stopped.program.param.ρ :=
  tune_ratio_ge Trace.catalogue production_A_pos

theorem stopped_root_capacity_gt : 2^76 < 2 ^ Dfs.rootExponent Stopped.program :=
  tune_root_capacity_gt Trace.catalogue production_A_pos

private theorem tree_size_pos {ι : Type} {n : ℕ} (t : Tree ι n) : 0 < t.size := by
  induction t with
  | send i u => simp [Tree.size, Rewrite.send]
  | test g y z hy hz =>
    rw [Tree.size]
    omega

private theorem choose_size_ge (g : Rule Bool) (p q : Part) :
    p.size + 1 ≤ (Part.choose g p q).size := by
  have h := tree_size_pos g.tree
  simp only [Part.choose, Rule.size]
  omega

/-- Each additional input length adds at least one instruction, even if the
dispatched parts all have size zero. -/
theorem dispatch_size (f : ℕ → Part × ℕ) (N : ℕ) :
    N ≤ (dispatchCode f N).1.size := by
  induction N with
  | zero => exact Nat.zero_le _
  | succ N ih =>
    cases hp : dispatchCode f N with
    | mk p C =>
      cases hq : f (N + 1) with
      | mk q D =>
        rw [dispatchCode, hp, hq]
        rw [hp] at ih
        exact (Nat.succ_le_succ ih).trans (choose_size_ge _ _ _)

/-- The generated plotter part itself, not just its root capacity, has more
than `2^76` instructions. -/
theorem plotter_size_gt {a b : Trace.Static.Code Key}
    (ha : Trace.Static.Represents a Trace.cellMasks)
    (hb : Trace.Static.Represents b Trace.pairMasks) :
    2^76 < (plotter a b).1.size := by
  simp only [plotter, parameters_spec ha hb, compile]
  exact stopped_root_capacity_gt.trans_le (dispatch_size _ _)

theorem production_plotter_size_gt :
    2^76 < (plotter (Trace.Static.cell ()) (Trace.Static.pair ())).1.size :=
  plotter_size_gt Trace.Static.cell_spec Trace.Static.pair_spec

end Lumii.PlaneCut.Ram.Unroll
