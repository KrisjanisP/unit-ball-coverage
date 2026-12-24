import Lumii.PlaneCut.Ram.Device.Line

/-! Relocating a device's ROM after a prefix, without changing its execution. -/

namespace Lumii.PlaneCut.Ram.Device
noncomputable section
variable {r s : ℕ}

def shift (k : ℕ) : Op r s → Op r s
  | .pop a empty => .pop a (k + empty)
  | .branch le => .branch (k + le)
  | .jump target => .jump (k + target)
  | op => op

def prepend (M : Device r s) (P : List (Op r s)) : Device r s :=
  ⟨P ++ M.rom.map (shift P.length)⟩

def moved (P : List (Op r s)) (x : Store r s) : Store r s :=
  {x with pc := P.length + x.pc}

theorem prepend_fits (M : Device r s) (P : List (Op r s)) : (M.prepend P).Fits 0 P := by
  simpa only [Fits, prepend, List.drop_zero] using
    List.prefix_append P (M.rom.map (shift P.length))

private theorem act_shift (P : List (Op r s)) (op : Op r s) (x : Store r s) :
    act (shift P.length op) (moved P x) = moved P (act op x) := by
  cases op with
  | scalar op =>
    cases h : run x.reg [op] x.data <;> simp [shift, act, moved, h, Nat.add_assoc]
  | save i =>
    cases h : x.data <;> simp [shift, act, moved, h, Nat.add_assoc]
  | push a =>
    cases h : x.data <;> simp [shift, act, moved, h, Nat.add_assoc]
  | pop a empty =>
    cases h : x.tape a <;> simp [shift, act, moved, h, Nat.add_assoc]
  | branch le =>
    cases h : x.data with
    | nil => simp [shift, act, moved, h]
    | cons b t =>
      cases t with
      | nil => simp [shift, act, moved, h]
      | cons a t =>
        by_cases hab : a ≤ b <;> simp [shift, act, moved, h, hab, Nat.add_assoc]
  | jump target => rfl

private theorem prepend_step (M : Device r s) (P : List (Op r s)) (x : Store r s) :
    (M.prepend P).step (moved P x) = moved P (M.step x) := by
  have h : (M.prepend P).rom[(moved P x).pc]? =
      M.rom[x.pc]?.map (shift P.length) := by
    change (P ++ M.rom.map (shift P.length))[P.length + x.pc]? = _
    rw [List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_map]
  unfold step
  rw [h]
  cases M.rom[x.pc]? with
  | none => rfl
  | some op => exact act_shift P op x

theorem prepend_iterate (M : Device r s) (P : List (Op r s)) (x : Store r s) (i : ℕ) :
    (M.prepend P).step^[i] (moved P x) = moved P (M.step^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, prepend_step]

theorem prepend_output (M : Device r s) (P : List (Op r s)) (x : Store r s) :
    (M.prepend P).output (moved P x) = M.output x := by
  simp [output, prepend, moved]

theorem moved_width (P : List (Op r s)) (x : Store r s) : (moved P x).width = x.width := rfl

end
end Lumii.PlaneCut.Ram.Device
