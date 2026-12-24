import Lumii.PlaneCut.Ram.Device
import Lumii.PlaneCut.Control.Trip

namespace Lumii.PlaneCut.Ram

variable {r s : ℕ}

private theorem run_single_length (reg : Fin r → ℝ) (op : Inst r) (u v : List ℝ)
    (h : run reg [op] u = some v) : v.length ≤ u.length + 1 := by
  -- The largest operand arity is four (`Inst.le`).
  cases op <;>
    obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, u⟩⟩⟩⟩ := u <;>
    cases h <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem tape_update_balance (tape : Fin (s + 1) → List ℝ) (a : Fin (s + 1))
    (u : List ℝ) :
    (∑ b, (Function.update tape a u b).length) + (tape a).length =
      (∑ b, (tape b).length) + u.length := by
  classical
  have h : (∑ b ∈ Finset.univ.erase a, (Function.update tape a u b).length) =
      ∑ b ∈ Finset.univ.erase a, (tape b).length := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  have h₁ := Finset.sum_erase_add Finset.univ
    (fun b => (Function.update tape a u b).length) (Finset.mem_univ a)
  have h₂ := Finset.sum_erase_add Finset.univ
    (fun b => (tape b).length) (Finset.mem_univ a)
  rw [h, Function.update_self] at h₁
  omega

private theorem Device.act_width (op : Op r s) (x : Store r s) :
    (Device.act op x).width ≤ x.width + 1 := by
  cases op with
  | scalar op =>
      cases h : run x.reg [op] x.data with
      | none => simp [Device.act, h]
      | some t =>
          have ht := run_single_length _ _ _ _ h
          simp only [Device.act, h, Store.width]
          omega
  | save j =>
      cases h : x.data <;> simp only [Device.act, h, Store.width, List.length_cons] <;> omega
  | push a =>
      cases h : x.data with
      | nil => simp [Device.act, h]
      | cons v t =>
          have ht := tape_update_balance x.tape a (v :: x.tape a)
          simp only [List.length_cons] at ht
          simp only [Device.act, h, Store.width, List.length_cons]
          omega
  | pop a e =>
      cases h : x.tape a with
      | nil => simp [Device.act, h, Store.width]
      | cons v t =>
          have ht := tape_update_balance x.tape a t
          rw [h, List.length_cons] at ht
          simp only [Device.act, h, Store.width, List.length_cons]
          omega
  | branch le =>
      cases h : x.data with
      | nil => simp [Device.act, h]
      | cons b t =>
          cases t <;> simp only [Device.act, h, Store.width, List.length_cons] <;> omega
  | jump j => simp [Device.act, Store.width]

theorem Device.step_width (M : Device r s) (x : Store r s) :
    (M.step x).width ≤ x.width + 1 := by
  cases h : M.rom[x.pc]? with
  | none => simp [Device.step, h]
  | some op => simpa only [Device.step, h] using Device.act_width op x

theorem Device.iterate_width (M : Device r s) (x : Store r s) (i : ℕ) :
    (M.step^[i] x).width ≤ x.width + i := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (M.step_width _).trans (Nat.add_le_add_right ih 1)

theorem Device.trip_of_eq (M : Device r s) {x y : Store r s} {i : ℕ}
    (h : M.step^[i] x = y) : Control.Trip M.step Store.width x y i (x.width + i) :=
  ⟨i, le_rfl, h, fun j hj => (M.iterate_width x j).trans (Nat.add_le_add_left hj x.width)⟩

end Lumii.PlaneCut.Ram
