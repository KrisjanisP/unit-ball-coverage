import Lumii.PlaneCut.Ram.Step
import Lumii.PlaneCut.Ram.Bundle

/-!
A fixed finite program with scalar registers, an operand stack and a
fixed number of data stacks. A transition performs one guarded scalar
instruction, one word transfer, or a branch. No drawing or list-valued
function is an instruction. Falling off the code halts; operand
underflow leaves the whole configuration stuck.
-/

open Lumii.SphereChart
namespace Lumii.PlaneCut.Ram
noncomputable section
open Input Direct

inductive Op (r s : ℕ) where
  | scalar (op : Inst r)
  | save (i : Fin r)
  | push (a : Fin (s+1))
  | pop (a : Fin (s+1)) (empty : ℕ)
  | branch (le : ℕ)
  | jump (target : ℕ)

structure Store (r s : ℕ) where
  pc : ℕ
  reg : Fin r → ℝ
  data : List ℝ
  tape : Fin (s+1) → List ℝ

variable {r s : ℕ}

/-- Program counter, registers, one top pointer per stack, and all
stack contents. Include the input even before the first pop. -/
def Store.width (x : Store r s) :=
  1 + r + (s+2) + x.data.length + ∑ a, (x.tape a).length

def Store.start (L : List Row) : Store r s :=
  ⟨0,fun _ => 0,[],fun a => if a = 0 then flatten rowWords L else []⟩

theorem Store.start_width (L : List Row) :
    (Store.start L : Store r s).width = 1+r+(s+2)+5*L.length := by
  simp [Store.start,Store.width,apply_ite List.length,flatten_length]

structure Device (r s : ℕ) where
  rom : List (Op r s)

namespace Device

def act (op : Op r s) (x : Store r s) : Store r s :=
  let y := {x with pc := x.pc+1}
  match op with
  | .scalar op =>
    match run x.reg [op] x.data with
    | none => x
    | some t => {y with data := t}
  | .save i =>
    match x.data with
    | [] => x
    | v::t => {y with reg := Function.update x.reg i v, data := t}
  | .push a =>
    match x.data with
    | [] => x
    | v::t => {y with data := t, tape := Function.update x.tape a (v::x.tape a)}
  | .pop a empty =>
    match x.tape a with
    | [] => {x with pc := empty}
    | v::t => {y with data := v::x.data, tape := Function.update x.tape a t}
  | .branch le =>
    match x.data with
    | b::a::t => {x with pc := if a ≤ b then le else x.pc+1, data := t}
    | _ => x
  | .jump target => {x with pc := target}

def step (M : Device r s) (x : Store r s) :=
  match M.rom[x.pc]? with
  | none => x
  | some op => act op x

def output (M : Device r s) (x : Store r s) : Option Answer :=
  if M.rom.length ≤ x.pc then
    match x.data with
    | a::b::v::_ => some (point a b,v)
    | _ => none
  else none

theorem output_fixed {M : Device r s} {x : Store r s} {a : Answer}
    (h : M.output x = some a) : M.step x = x := by
  unfold output at h
  split at h
  · rename_i he
    simp only [step,List.getElem?_eq_none he]
  · contradiction

/-- Run scalar code in place in any surrounding ROM and with any
contents on the other stacks. -/
theorem segment (M : Device r s) (x : Store r s) (code : List (Inst r))
    (wired : ∀ i op, code[i]? = some op → M.rom[x.pc+i]? = some (.scalar op))
    (p : List (Inst r)) (hp : p <+: code) (t : List ℝ) (ht : run x.reg p x.data = some t) :
    M.step^[p.length] x = {x with pc := x.pc + p.length, data := t} := by
  refine run_iterate x.reg code M.step (fun i u => {x with pc := x.pc+i,data := u})
    ?_ p hp x.data t ht
  intro i a b op h he
  simp only [step,wired _ _ h,act,he,add_assoc]

/-- A standalone scalar program on a machine with one data tape. -/
def scalar (code : List (Inst r)) : Device r 0 := ⟨code.map Op.scalar⟩

theorem scalar_prefix (v : Fin r → ℝ) (code : List (Inst r))
    (p : List (Inst r)) (hp : p <+: code) (t : List ℝ) (ht : run v p [] = some t) :
    (scalar code).step^[p.length] ⟨0,v,[],fun _ => []⟩ =
      ⟨p.length,v,t,fun _ => []⟩ := by
  have hw (i : ℕ) (op : Inst r) (h : code[i]? = some op) :
      (scalar code).rom[0+i]? = some (.scalar op) := by
    simp only [scalar,zero_add,List.getElem?_map,h,Option.map_some]
  simpa only [zero_add] using
    (scalar code).segment ⟨0,v,[],fun _ => []⟩ code hw p hp t ht

theorem child_program (c : Cell) (r : Row) :
    let M := scalar Bundle.code
    let x : Store 15 0 := ⟨0,Bundle.input c r,[],fun _ => []⟩
    M.step^[5252] x = {x with pc := 5252,data := [pay r c.expand.band.probe,
      Conflict.test.compute (Conflict.input c.expand r.key)]} ∧
      ∀ i ≤ 5252, (M.step^[i] x).width ≤ 72 := by
  dsimp only
  constructor
  · have h := scalar_prefix _ _ _ (List.prefix_refl _) _ (Bundle.run_spec c r)
    rw [Bundle.code_length,Conflict.probe_eq] at h
    exact h
  · intro i hi
    have hp := List.take_prefix i Bundle.code
    obtain ⟨t,ht,hl⟩ := Bundle.prefix_spec (Bundle.input c r) _ hp
    have h := scalar_prefix _ _ _ hp _ ht
    rw [List.length_take,Bundle.code_length,min_eq_left hi] at h
    rw [h]
    simp [Store.width]
    omega

end Device
end
end Lumii.PlaneCut.Ram
