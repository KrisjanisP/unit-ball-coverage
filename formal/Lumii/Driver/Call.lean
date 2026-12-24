import Lumii.PlaneCut.Ram.Part
import Lumii.PlaneCut.Ram.Device.Above
import Lumii.PlaneCut.Ram.Device.Relocate

/-! Embed a standalone machine as a relocatable part. All exits from its
ROM lead to a single jump to the caller's continuation. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite Lumii.PlaneCut.Ram.Scan
open Lumii.PlaneCut.Control

namespace Lumii.Driver
noncomputable section

private def wipe : List (Fin 15) → List Ins
  | [] => []
  | i :: l => .scalar .zero :: .save i :: wipe l

private theorem wipe_line (x : Stacks) (l : List (Fin 15)) (a : ℕ) (v : Fin 15 → ℝ) :
    Device.Line (x.store a v) (wipe l)
      (x.store (a + (wipe l).length) (fun j => if j ∈ l then 0 else v j)) := by
  induction l generalizing a v with
  | nil => simp [wipe, Device.Line]
  | cons i l ih =>
    have hv : (fun j => if j ∈ i :: l then 0 else v j) =
        (fun j => if j ∈ l then 0 else Function.update v i 0 j) := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [h]
    have ha : a + (wipe (i :: l)).length = a + 2 + (wipe l).length := by
      simp only [wipe, List.length_cons]; omega
    rw [ha, hv]
    exact ⟨Or.inr rfl, Or.inr rfl, ih (a + 2) (Function.update v i 0)⟩

private def initCode := wipe (List.finRange 15)

private theorem init_length : initCode.length = 30 := rfl

private theorem init_eq {N : Machine} {a : ℕ} (hf : N.Fits a initCode)
    (x : Stacks) (v : Fin 15 → ℝ) :
    N.step^[30] (x.store a v) = x.store (a + 30) (fun _ => 0) := by
  have hl := wipe_line x (List.finRange 15) a v
  simp only [List.mem_finRange, ite_true] at hl
  exact hf.line rfl hl

private def capTarget (n : ℕ) : Ins → Ins
  | .pop i e => .pop i (min e n)
  | .branch j => .branch (min j n)
  | .jump j => .jump (min j n)
  | op => op

private def body (M : Machine) (a : ℕ) :=
  M.rom.map (Device.shift a ∘ capTarget M.rom.length)

/-- Clear the registers, run a relocated copy of `M`, then return. -/
def call (M : Machine) : Part where
  size := M.rom.length + 31
  code a z := initCode ++ (body M (a + 30) ++ [.jump z])
  length a z := by
    simp only [List.length_append, init_length, body, List.length_map, List.length_cons,
      List.length_nil]
    omega

private def place (a n : ℕ) (x : Mem) : Mem := {x with pc := a + min x.pc n}

private theorem act_place (a n : ℕ) (x : Mem) (hp : x.pc < n) (op : Ins) :
    Device.act (Device.shift a (capTarget n op)) (place a n x) =
      place a n (Device.act op x) := by
  have hn : x.pc + 1 ≤ n := hp
  cases op with
  | scalar op =>
    cases h : run x.reg [op] x.data <;>
      simp [capTarget, Device.shift, Device.act, place, h, min_eq_left hp.le, min_eq_left hn,
        Nat.add_assoc]
  | save i =>
    cases h : x.data <;>
      simp [capTarget, Device.shift, Device.act, place, h, min_eq_left hp.le, min_eq_left hn,
        Nat.add_assoc]
  | push i =>
    cases h : x.data <;>
      simp [capTarget, Device.shift, Device.act, place, h, min_eq_left hp.le, min_eq_left hn,
        Nat.add_assoc]
  | pop i e =>
    cases h : x.tape i <;>
      simp [capTarget, Device.shift, Device.act, place, h, min_eq_left hp.le, min_eq_left hn,
        Nat.add_assoc]
  | branch j =>
    cases h : x.data with
    | nil => simp [capTarget, Device.shift, Device.act, place, h]
    | cons u d =>
      cases d with
      | nil => simp [capTarget, Device.shift, Device.act, place, h]
      | cons w d =>
        by_cases hw : w ≤ u <;>
          simp [capTarget, Device.shift, Device.act, place, h, hw, min_eq_left hp.le,
            min_eq_left hn, Nat.add_assoc]
  | jump j => rfl

private theorem body_trip {M N : Machine} {a t b : ℕ} {x y : Mem}
    (hf : N.Fits a (body M a)) (h : Trip M.step Store.width x y t b) :
    Trip N.step Store.width (place a M.rom.length x) (place a M.rom.length y) t b := by
  suffices hh : Trip N.step Store.width (place a M.rom.length x) (place a M.rom.length y)
      (1 * t) (b + 0) by simpa using hh
  refine h.refine N.step Store.width (place a M.rom.length) 1 0 (fun _ => le_rfl) ?_
  intro u
  cases e : M.rom[u.pc]? with
  | none =>
    -- The original machine is halted. Do not execute the return jump yet.
    have he : M.step u = u := by simp only [Device.step, e]
    rw [he, max_self]
    exact (Trip.refl N.step Store.width _).mono (Nat.zero_le _) le_rfl
  | some op =>
    have hp := (List.getElem?_eq_some_iff.mp e).choose
    have hg : N.rom[a + u.pc]? = some (Device.shift a (capTarget M.rom.length op)) := by
      apply hf.get
      simp only [body, List.getElem?_map, e, Option.map_some, Function.comp_apply]
    have hs : N.step (place a M.rom.length u) = place a M.rom.length (M.step u) := by
      have hpc : (place a M.rom.length u).pc = a + u.pc := by
        simp only [place, min_eq_left hp.le]
      rw [Device.step, hpc, hg, Device.step, e]
      exact act_place _ _ u hp op
    have single := Trip.single N.step Store.width (place a M.rom.length u)
    rw [hs] at single
    exact single

theorem call_run (M : Machine) (x y : Stacks) (t b : ℕ) {pc : ℕ} {v : Fin 15 → ℝ}
    (hpc : M.rom.length ≤ pc)
    (h : Lumii.PlaneCut.Control.Trip M.step Store.width (x.store 0 (fun _ => 0))
      (y.store pc v) t b) (s : List ℝ) :
    (call M).Runs {x with data := x.data ++ s} {y with data := y.data ++ s}
      (t + 31) (b + s.length + 31) := by
  intro N a z hf w
  change N.Fits a (initCode ++ (body M (a + 30) ++ [.jump z])) at hf
  have start := N.trip_of_eq (init_eq hf.left x w)
  have rest := hf.right
  rw [init_length] at rest
  have mid := body_trip rest.left h
  have endFit := rest.right
  rw [body, List.length_map] at endFit
  have exit := endFit.single (y.store (a + 30 + M.rom.length) v) rfl
  have last : N.step^[1] (y.store (a + 30 + M.rom.length) v) = y.store z v := exit
  change Trip N.step Store.width (x.store (a + 30) (fun _ => 0))
    (y.store (a + 30 + min pc M.rom.length) v) t b at mid
  rw [min_eq_right hpc] at mid
  have whole := (start.join mid).join (N.trip_of_eq last)
  obtain ⟨k, _, e, bound⟩ := h
  have hx : (x.store a w).width ≤ b := bound 0 (Nat.zero_le _)
  have hy : (y.store pc v).width ≤ b := by rw [← e]; exact bound k le_rfl
  refine ⟨v, (N.trip_above whole s).mono (by omega) ?_⟩
  rw [Quad.width] at hx hy
  simp only [Quad.width]
  omega

end
end Lumii.Driver
