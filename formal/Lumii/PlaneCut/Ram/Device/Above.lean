import Lumii.PlaneCut.Ram.Device.Growth
import Lumii.PlaneCut.Ram.Device.Suffix

namespace Lumii.PlaneCut.Ram.Device

open Control

variable {r s : ℕ} (M : Device r s)

private theorem step_above_or_fixed (x : Store r s) (u : List ℝ) :
    M.step x = x ∨
      M.step {x with data := x.data ++ u} =
        {M.step x with data := (M.step x).data ++ u} := by
  cases h : M.rom[x.pc]? with
  | none => exact Or.inl (by simp only [step, h])
  | some op =>
    simp only [step, h]
    cases op with
    | scalar op =>
      cases hr : run x.reg [op] x.data with
      | none => exact Or.inl (by simp only [act, hr])
      | some t =>
        exact Or.inr (by simp only [act, hr, run_above _ _ _ _ u hr])
    | save j =>
      cases hd : x.data with
      | nil => exact Or.inl (by simp only [act, hd])
      | cons v t => exact Or.inr (by simp only [act, hd, List.cons_append])
    | push a =>
      cases hd : x.data with
      | nil => exact Or.inl (by simp only [act, hd])
      | cons v t => exact Or.inr (by simp only [act, hd, List.cons_append])
    | pop a e =>
      exact Or.inr (by cases ht : x.tape a <;> simp only [act, ht, List.cons_append])
    | branch le =>
      cases hd : x.data with
      | nil => exact Or.inl (by simp only [act, hd])
      | cons v t =>
        cases t with
        | nil => exact Or.inl (by simp only [act, hd])
        | cons w t => exact Or.inr (by simp only [act, hd, List.cons_append])
    | jump j => exact Or.inr rfl

/-- A trip can run above extra operand words, adding only their length to its width bound. -/
theorem trip_above {x y : Store r s} {n b : ℕ}
    (h : Trip M.step Store.width x y n b) (u : List ℝ) :
    Trip M.step Store.width {x with data := x.data ++ u} {y with data := y.data ++ u}
      n (b + u.length) := by
  let lift (z : Store r s) : Store r s := {z with data := z.data ++ u}
  have width_le (z : Store r s) (hz : z.width ≤ b) : (lift z).width ≤ b + u.length := by
    simp only [lift, Store.width, List.length_append] at hz ⊢
    omega
  have follow : ∀ (k : ℕ) (z : Store r s), (∀ i ≤ k, (M.step^[i] z).width ≤ b) →
      Trip M.step Store.width (lift z) (lift (M.step^[k] z)) k (b + u.length) := by
    intro k
    induction k with
    | zero =>
      intro z w
      exact (Trip.refl M.step Store.width (lift z)).mono le_rfl (width_le z (w 0 le_rfl))
    | succ k ih =>
      intro z w
      have hz := width_le z (w 0 (Nat.zero_le _))
      rcases M.step_above_or_fixed z u with hf | hs
      · rw [Function.iterate_fixed hf]
        exact (Trip.refl M.step Store.width (lift z)).mono (Nat.zero_le _) hz
      · have hs' : M.step (lift z) = lift (M.step z) := hs
        have tail := ih (M.step z) (fun i hi => by
          rw [← Function.iterate_succ_apply]
          exact w (i + 1) (Nat.succ_le_succ hi))
        rw [← hs'] at tail
        rw [Function.iterate_succ_apply]
        exact (Trip.before (lift z) tail).mono (Nat.add_comm 1 k).le (max_le hz le_rfl)
  obtain ⟨k, hk, e, w⟩ := h
  have result := (follow k x w).mono hk le_rfl
  rw [e] at result
  exact result

end Lumii.PlaneCut.Ram.Device
